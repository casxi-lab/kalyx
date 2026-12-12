//! The input syntax: the one grammar of the library's input, read into terms
//! of the term core and scopes of the assumption system.
//!
//! [`parse`] reads a value expression of numbers, named constants (`pi`, `i`),
//! identifiers, calls of registered functions, special forms (`piecewise`,
//! `derivative`, `substitute`) and algebraic literals (`root(p, k)`,
//! `croot(p, k)`), `+`, `-`, `*`, `/`, `^`, parentheses and unary minus, and
//! returns its canonical [`Term`]. [`parse_condition`] reads a
//! condition (`true`, `false`, comparisons, `is_<property>`, `defined`, `not`,
//! `and`, `or`) into a canonical rank-7 condition [`Term`]. [`parse_binding`]
//! reads a binding `identifier = expression`, and [`parse_scope`] reads a
//! comma-separated assumption scope `identifier: property, ...` into an
//! [`Assumptions`] value.
//!
//! Reading and building are two separate stages: the parser first reads the
//! whole input into a private syntax tree or fact list, with an explicit stack
//! and without evaluating anything, so every syntax error, unknown call head,
//! arity mismatch, duplicate binding and parser limit is reported before any
//! term or scope is built; the builder then turns the tree into a canonical
//! term (lazily skipping the unselected branch of a `piecewise` whose
//! condition reduces to `true` or `false`) or builds the assumption scope.
//! Neither stage recurses natively, so native stack use does not grow with
//! input nesting.
//!
//! The grammar, with its precedence and associativity, the lexical rules of
//! numbers and identifiers, the reserved names and the mapping to the term
//! core, is stated in `docs/semantics.md`; the limits, charges, spans and
//! errors of the parser are stated in the component contract,
//! `docs/components/syntax/contract.md`.
//!
//! ```
//! use kalyx::context::CancelFlag;
//! use kalyx::syntax::{parse, parse_binding, parse_condition, parse_scope};
//! use kalyx::{Context, ErrorKind, FaultKind, Limits, Span};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let term = parse("-2^2 + 2^3^2", &mut context)?;
//! assert_eq!(term.display(&mut context)?, "508");
//! let term = parse("(y + x)^2 / 2", &mut context)?;
//! assert_eq!(term.display(&mut context)?, "1/2*(x + y)^2");
//! let sine = parse("sin(x) + pi", &mut context)?;
//! assert_eq!(sine.display(&mut context)?, "pi + sin(x)");
//!
//! let cond = parse_condition("and(x > 0, is_real(x))", &mut context)?;
//! assert_eq!(cond.display(&mut context)?, "and(x > 0, is_real(x))");
//! let (name, value) = parse_binding("x = 2*pi", &mut context)?;
//! assert_eq!(name, "x");
//! assert_eq!(value.display(&mut context)?, "2*pi");
//! let scope = parse_scope("x: positive, y: integer", &mut context)?;
//! assert_eq!(scope.len(), 2);
//!
//! let error = parse("2^(1/2)", &mut context).unwrap_err();
//! assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::NonIntegerExponent));
//! assert_eq!(error.span(), Span::new(2, 7));
//! let error = parse("foo(x)", &mut context).unwrap_err();
//! assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
//! assert_eq!(error.span(), Span::new(0, 3));
//! # Ok::<(), kalyx::Error>(())
//! ```

mod build;
pub(crate) use build::{build_complex_root, build_real_root};
mod lexer;
mod parser;
#[cfg(test)]
mod tests;
pub(crate) mod tree;

pub(crate) use tree::SyntaxTree;

use crate::assumptions::Assumptions;
use crate::term::Term;
use crate::{Context, Result};

/// The canonical value term of the expression `source`.
///
/// `source` is read in the `input` grammar of `docs/semantics.md`: numbers
/// such as `12` and `1.5`, the named constants `pi` and `i`, `undefined`,
/// identifiers, calls of registered functions (`sin`, `cos`, `tan`, `asin`,
/// `acos`, `atan`, `exp`, `log`, `sqrt`, `rootn`, `abs`), special forms
/// (`piecewise`, `derivative`, `substitute`) and algebraic literals
/// (`root(p, k)`, `croot(p, k)`), `+`, `-`, `*`, `/`, `^`,
/// parentheses and unary minus, where `^` binds tightest and is
/// right-associative, unary minus binds less tightly than `^`, and `*`, `/`,
/// `+` and `-` are left-associative in the usual order. The term is built
/// through the constructors of the term core: a subtraction adds the negation
/// of its operand, a division multiplies by the power $-1$ of its divisor,
/// exponents must be integer constants, and `piecewise` evaluates only its
/// chosen branch when its condition canonicalizes to `true` or `false`.
///
/// Before reading any byte, `parse` checks `source.len()` against
/// `max_input_bytes` and level 1 against `max_depth`. While reading, it
/// checks syntax depth against `max_depth` and syntax node count with
/// `check_storage` at scope `Value`. Every step is charged, and every error
/// carries the byte span of the text that caused it.
///
/// # Errors
///
/// - `Fault(Syntax)` for input outside the grammar, including unknown call
///   heads, arity mismatches, empty argument lists, trailing commas, and
///   duplicate binding variables in `substitute`;
/// - `Fault(Unsupported)` for a reserved name (`pi`, `i`, `undefined`) in a
///   symbol-name slot (`derivative` variable or `substitute` binding name);
/// - `Fault(OutsideDomain)` when `undefined` is evaluated, for an exact
///   argument outside a function's domain, or for a non-integer or negative
///   `derivative` order;
/// - `Fault(NonIntegerExponent)` for an exponent that is not an integer
///   constant, and `Fault(DivisionByZero)` for a division by zero or a
///   negative power of zero;
/// - `ResourceLimit` with `LimitField::InputBytes`, `LimitField::Depth` or
///   `LimitField::Nodes` for the limits of the parser, and the limits of the
///   decimal literals and of the term core;
/// - the request failures of the charges, and `Fault(Internal)` when an
///   internal invariant is broken.
pub fn parse(source: &str, context: &mut Context) -> Result<Term> {
    let tree = parser::read(source, context)?;
    build::build(source, tree, context)
}

/// The canonical rank-7 condition term of `source`.
///
/// `source` is read in the `condition_input` grammar of `docs/semantics.md`:
/// `true`, `false`, comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) of two
/// value expressions, property predicates `is_<property>(u)`, definedness
/// predicates `defined(u)`, and strong Kleene connectives `not(c)`,
/// `and(c1, c2, ...)` and `or(c1, c2, ...)`. Parenthesized conditions and
/// chained comparisons are not part of the grammar.
///
/// # Errors
///
/// As [`parse`], for condition syntax and its embedded value expressions.
pub fn parse_condition(source: &str, context: &mut Context) -> Result<Term> {
    let tree = parser::read_condition(source, context)?;
    build::build(source, tree, context)
}

/// The `(name, value)` pair of the binding `source`.
///
/// `source` is read in the `binding_input` grammar of `docs/semantics.md`:
/// a non-reserved symbol identifier, `=`, and a value expression.
///
/// # Errors
///
/// As [`parse`], with `Fault(Unsupported)` when the bound name is reserved
/// (`pi`, `i`, `undefined`) and `Fault(Syntax)` when `=` is missing or
/// trailing tokens remain.
pub fn parse_binding(source: &str, context: &mut Context) -> Result<(String, Term)> {
    let binding = parser::read_binding(source, context)?;
    build::build_binding(source, binding, context)
}

/// The assumption scope of `source`.
///
/// `source` is read in the `scope_input` grammar of `docs/semantics.md`: one
/// or more comma-separated facts `identifier: property`, where each property
/// is one of the nine mathematical property names of [`crate::assumptions::Property`].
/// `:` is accepted only in this entry point.
///
/// # Errors
///
/// - `Fault(Syntax)` for empty input, trailing commas, missing `:`, unknown
///   property names, or unexpected tokens;
/// - `Fault(Unsupported)` for a reserved symbol name (`pi`, `i`, `undefined`);
/// - `Fault(ContradictoryAssumptions)` when two facts for the same symbol
///   contradict each other, carrying the span of the contradicting fact;
/// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn parse_scope(source: &str, context: &mut Context) -> Result<Assumptions> {
    let facts = parser::read_scope(source, context)?;
    build::build_scope(source, &facts, context)
}

/// Parses `source` under `input` into a postorder syntax tree without building terms.
pub(crate) fn read_tree(source: &str, context: &mut Context) -> Result<tree::SyntaxTree> {
    parser::read(source, context)
}
