//! The dispatch table of the command entry and its operations.
//!
//! The table is the one place that registers the operations by name: a
//! request names its operation, the table gives the operation of that name,
//! and a `match` runs it. A name that the table does not hold is an unknown
//! operation, whose message lists the operations of the table.
//! Each operation has a signature, the roles of the operand table that it
//! reads.

use crate::algebra;
use crate::coefficient::Rationals;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::Term;
use crate::{Context, Error, ErrorKind, FaultKind, Result, Settled};

use super::operands::{self, Presence, Role, Signature, Table};
use super::{Answer, DivremAnswer, GcdexAnswer, Request};

/// An operation of the command entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CommandOperation {
    /// `eval`: the exact number of the input.
    Eval,
    /// `expand`: the polynomial of the input in the variable, as a term.
    Expand,
    /// `diff`: the derivative of that polynomial by the variable, as a term.
    Diff,
    /// `divrem`: polynomial division with remainder over $\mathbb{Q}[x]$.
    Divrem,
    /// `gcd`: monic greatest common divisor over $\mathbb{Q}[x]$.
    Gcd,
    /// `gcdex`: extended Euclidean algorithm over $\mathbb{Q}[x]$.
    Gcdex,
    /// `resultant`: Sylvester resultant over $\mathbb{Q}[x]$.
    Resultant,
    /// `discriminant`: polynomial discriminant over $\mathbb{Q}[x]$.
    Discriminant,
    /// `compose`: polynomial composition over $\mathbb{Q}[x]$.
    Compose,
    /// `squarefree`: Yun square-free decomposition over $\mathbb{Q}[x]$.
    Squarefree,
}

/// The dispatch table: each operation and its name.
pub(super) const OPERATIONS: [(&str, CommandOperation); 10] = [
    ("eval", CommandOperation::Eval),
    ("expand", CommandOperation::Expand),
    ("diff", CommandOperation::Diff),
    ("divrem", CommandOperation::Divrem),
    ("gcd", CommandOperation::Gcd),
    ("gcdex", CommandOperation::Gcdex),
    ("resultant", CommandOperation::Resultant),
    ("discriminant", CommandOperation::Discriminant),
    ("compose", CommandOperation::Compose),
    ("squarefree", CommandOperation::Squarefree),
];

/// The signature with one required role `"divisor"`.
const DIVREM_SIGNATURE: Signature = Signature {
    roles: &[Role {
        name: "divisor",
        presence: Presence::Required,
    }],
};

/// The signature with one required role `"right"`.
const BINARY_RIGHT_SIGNATURE: Signature = Signature {
    roles: &[Role {
        name: "right",
        presence: Presence::Required,
    }],
};

/// The signature with one required role `"inner"`.
const COMPOSE_SIGNATURE: Signature = Signature {
    roles: &[Role {
        name: "inner",
        presence: Presence::Required,
    }],
};

/// The names of the nested categories: the fixed steps of the library that
/// an operation enters and that are not operations of the dispatch table. A
/// nested frame of an error takes the name of the operation that its step
/// is, or one of these names; no category name is the name of an operation.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "no operation of this release enters a nested category; the unit tests reach it"
    )
)]
pub(super) const CATEGORY_NAMES: [&str; 3] =
    ["algebraic-evaluation", "complex-embedding", "membership"];

/// The most nested frames that an error of a request has, the frames after
/// its entry frame.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "no operation of this release enters a nested category; the unit tests reach it"
    )
)]
pub(super) const NESTED_FRAMES: usize = 1;

/// The entry of the table named `name`, compared byte for byte: the name of
/// the table and its operation. Reads at most the bytes of the longest name
/// of the table, and charges nothing.
///
/// # Errors
///
/// `Fault(Unsupported)`, without a span, when no operation has that name.
pub(super) fn lookup(name: &str) -> Result<(&'static str, CommandOperation)> {
    let mut index = 0;
    while index < OPERATIONS.len() {
        let (known, operation) = OPERATIONS[index];
        if name == known {
            return Ok((known, operation));
        }
        index += 1;
    }
    Err(Error::new(
        FaultKind::Unsupported,
        None,
        "unknown operation: the operations of this release are eval, expand, diff, divrem, gcd, gcdex, resultant, discriminant, compose and squarefree",
    ))
}

/// The signature of `operation`.
pub(super) const fn signature(operation: CommandOperation) -> Signature {
    match operation {
        CommandOperation::Eval
        | CommandOperation::Expand
        | CommandOperation::Diff
        | CommandOperation::Discriminant
        | CommandOperation::Squarefree => Signature::INPUT_ONLY,
        CommandOperation::Divrem => DIVREM_SIGNATURE,
        CommandOperation::Gcd | CommandOperation::Gcdex | CommandOperation::Resultant => {
            BINARY_RIGHT_SIGNATURE
        }
        CommandOperation::Compose => COMPOSE_SIGNATURE,
    }
}

/// Runs `operation`, named `name` in the table, on `request`: steps 3 to 8
/// of the order of a request.
pub(super) fn run(
    name: &'static str,
    operation: CommandOperation,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let table = operands::check_table(name, &signature(operation), &request.operands, context)?;
    match operation {
        CommandOperation::Eval => eval(name, &table, request, context),
        CommandOperation::Expand => expand(name, &table, request, context),
        CommandOperation::Diff => diff(name, &table, request, context),
        CommandOperation::Divrem => divrem(name, &table, request, context),
        CommandOperation::Gcd => gcd(name, &table, request, context),
        CommandOperation::Gcdex => gcdex(name, &table, request, context),
        CommandOperation::Resultant => resultant(name, &table, request, context),
        CommandOperation::Discriminant => discriminant(name, &table, request, context),
        CommandOperation::Compose => compose(name, &table, request, context),
        CommandOperation::Squarefree => squarefree(name, &table, request, context),
    }
}

/// `eval`: the canonical term of the input, which must be a number. A term
/// of this release that is not a number holds a symbol, and no symbol has a
/// value in an evaluation; the variable of the request is not read.
fn eval(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    if term.as_number().is_some() {
        Ok(Settled::Value(Answer::Term(term)))
    } else {
        Err(operands::at_operand(
            Error::new(
                FaultKind::UnknownSymbol,
                None,
                "eval needs a number, and the input holds a symbol, which has no value",
            ),
            name,
            0,
        ))
    }
}

/// `expand`: the polynomial of the input in the variable, converted back to
/// a term by the ring that built it.
fn expand(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, polynomial) = read_unary_polynomial(name, table, request, context)?;
    let expanded = operands::in_operand(ring.to_term(&polynomial, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(expanded)))
}

/// `diff`: the derivative by the variable of the polynomial of the input, as
/// a term.
fn diff(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let term = operands::read(name, table, request, context)?.input;
    let derivative = operands::in_operand(ring.differentiate(&term, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(derivative)))
}

/// `divrem`: polynomial division with remainder in $\mathbb{Q}[x]$.
fn divrem(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, dividend, divisor) = read_binary_polynomials(name, table, request, context)?;
    let division = operands::in_operand(
        ring.divide_with_remainder(&dividend, &divisor, context),
        name,
        0,
    )?;
    let quotient = operands::in_operand(ring.to_term(division.quotient(), context), name, 0)?;
    let remainder = operands::in_operand(ring.to_term(division.remainder(), context), name, 0)?;
    Ok(Settled::Value(Answer::Divrem(DivremAnswer {
        quotient,
        remainder,
    })))
}

/// `gcd`: monic greatest common divisor in $\mathbb{Q}[x]$.
fn gcd(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, left, right) = read_binary_polynomials(name, table, request, context)?;
    let g = operands::in_operand(
        algebra::multimodular_gcd(&ring, &left, &right, context),
        name,
        0,
    )?;
    let term = operands::in_operand(ring.to_term(&g, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `gcdex`: extended Euclidean algorithm in $\mathbb{Q}[x]$.
fn gcdex(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, a, b) = read_binary_polynomials(name, table, request, context)?;
    let bezout = operands::in_operand(ring.extended_gcd(&a, &b, context), name, 0)?;
    let left = operands::in_operand(ring.to_term(bezout.left(), context), name, 0)?;
    let right = operands::in_operand(ring.to_term(bezout.right(), context), name, 0)?;
    let gcd = operands::in_operand(ring.to_term(bezout.gcd(), context), name, 0)?;
    Ok(Settled::Value(Answer::Gcdex(GcdexAnswer {
        left,
        right,
        gcd,
    })))
}

/// `resultant`: Sylvester resultant in $\mathbb{Q}[x]$.
fn resultant(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, left, right) = read_binary_polynomials(name, table, request, context)?;
    let value = operands::in_operand(
        algebra::subresultant_resultant(&ring, &left, &right, context),
        name,
        0,
    )?;
    let term = operands::in_operand(Term::number(value, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `discriminant`: polynomial discriminant in $\mathbb{Q}[x]$.
fn discriminant(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, polynomial) = read_unary_polynomial(name, table, request, context)?;
    let value = operands::in_operand(algebra::discriminant(&ring, &polynomial, context), name, 0)?;
    let term = operands::in_operand(Term::number(value, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `compose`: polynomial composition in $\mathbb{Q}[x]$.
fn compose(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, outer, inner) = read_binary_polynomials(name, table, request, context)?;
    let composed = operands::in_operand(
        algebra::compose(&ring, &outer, &ring, &inner, context),
        name,
        0,
    )?;
    let term = operands::in_operand(ring.to_term(&composed, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `squarefree`: Yun square-free decomposition in $\mathbb{Q}[x]$.
fn squarefree(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let (ring, polynomial) = read_unary_polynomial(name, table, request, context)?;
    let decomposition = operands::in_operand(
        algebra::yun_squarefree(&ring, &polynomial, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::Squarefree(decomposition)))
}

/// Validates the request variable, reads `input`, and expands it into a
/// polynomial in $\mathbb{Q}[x]$.
fn read_unary_polynomial(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<(PolynomialRing, Polynomial)> {
    let ring = ring(&request.variable, context)?;
    let term = operands::read(name, table, request, context)?.input;
    let polynomial = operands::in_operand(ring.expand(&term, context), name, 0)?;
    Ok((ring, polynomial))
}

/// Validates the request variable, reads `input` and the single required role
/// operand, and expands both into polynomials in $\mathbb{Q}[x]$, attaching
/// each operand's own index on expansion errors.
fn read_binary_polynomials(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<(PolynomialRing, Polynomial, Polynomial)> {
    let ring = ring(&request.variable, context)?;
    let operands = operands::read(name, table, request, context)?;
    let (Some(role_entries), Some(role_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table for binary operation",
        ));
    };
    let (Some(entry), Some(role_term)) = (role_entries.first(), role_terms.first()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required role operand",
        ));
    };
    let left = operands::in_operand(ring.expand(&operands.input, context), name, 0)?;
    let right = operands::in_operand(ring.expand(role_term, context), name, entry.index)?;
    Ok((ring, left, right))
}

/// Step 5 of the order of a request: the ring $\mathbb{Q}[x]$ of the
/// variable `variable`. The ring checks the name by the rule of symbol names
/// before it charges; the span of such an error lies in the variable, not in
/// an operand, so it is left out, and the error has no frame.
fn ring(variable: &str, context: &mut Context) -> Result<PolynomialRing> {
    match PolynomialRing::new(Rationals, variable, context) {
        Ok(ring) => Ok(ring),
        Err(error) => Err(variable_error(error)),
    }
}

/// The error of a variable that the ring rejected, without a span; a request
/// failure of the charge, which has no span, stays as it is.
fn variable_error(error: Error) -> Error {
    match error.kind() {
        ErrorKind::Fault(FaultKind::Syntax) => Error::new(
            FaultKind::Syntax,
            None,
            "the variable is not a symbol name: a letter or `_` followed by letters, digits and `_`",
        ),
        ErrorKind::Fault(FaultKind::Unsupported) => Error::new(
            FaultKind::Unsupported,
            None,
            "the variable is a name reserved for a constant of a later release",
        ),
        ErrorKind::ResourceLimit
        | ErrorKind::Cancelled
        | ErrorKind::DeadlineExceeded
        | ErrorKind::Fault(_) => error,
    }
}
