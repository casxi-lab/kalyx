//! The input syntax: the one grammar of the library's input, read into terms
//! of the term core, assumption scopes, canonical real sets, embedded number
//! fields, number-field elements, and values.
//!
//! [`parse`] reads a value expression of numbers, named constants (`pi`, `i`),
//! identifiers, calls of registered functions, special forms (`piecewise`,
//! `derivative`, `substitute`) and algebraic literals (`root(p, k)`,
//! `croot(p, k)`), `+`, `-`, `*`, `/`, `^`, parentheses and unary minus, and
//! returns its canonical [`Term`]. [`parse_condition`] reads a
//! condition (`true`, `false`, comparisons, `is_<property>`, `defined`, `not`,
//! `and`, `or`) into a canonical rank-7 condition [`Term`]. [`parse_binding`]
//! reads a binding `identifier = expression`, [`parse_scope`] reads a
//! comma-separated assumption scope `identifier: property, ...`, where `&`
//! joins properties and `!` negates one, into an [`Assumptions`] value,
//! [`parse_real_set`] reads a real interval or finite
//! union (`reals()`, `union(...)`, `Icc`, `Ico`, `Ioc`, `Ioo`, `Ici`, `Iic`,
//! `Ioi`, `Iio`) into a canonical [`RealSet`], [`parse_number_field`] reads an
//! embedded number field `field(p, k)` into a [`NumberField`],
//! [`parse_field_element`] reads a self-contained number-field element
//! `field_element(field(p, k), e)` into a [`FieldElement`], and
//! [`parse_literal`] reads a truth value, a string, a list, a tuple, a record,
//! a map or an expression into a [`Value`].
//!
//! Four entry points read user functions, whose names and arities a
//! [`UserCallTable`] gives: [`parse_with_calls`] reads an expression that may
//! call them, [`parse_user_function`] the definition of one, [`parse_program`]
//! a program, and [`parse_call`] a call. They return the units of
//! [`crate::program`] and evaluate nothing.
//!
//! Reading and building are two separate stages: the parser first reads the
//! whole input into a private syntax tree, set tree, field/element tree, or
//! fact list, with an explicit stack and without evaluating anything, so every
//! syntax error, unknown call head, arity mismatch, duplicate binding, repeated
//! key and parser limit is reported before any term, scope, real set, number
//! field, field element, or value is built; the builder then turns the tree
//! into a canonical term (lazily skipping the unselected branch of a
//! `piecewise` whose condition reduces to `true` or `false`), builds the
//! assumption scope, evaluates exact real algebraic endpoints into a canonical
//! real set, expands and certifies an embedded number field and reduces its
//! field element, or builds the elements of a literal into its value. For an
//! input with user functions, the second stage compiles the tree instead.
//! Neither stage recurses natively, so native stack use does not grow with
//! input nesting.
//!
//! The grammar, with its precedence and associativity, the lexical rules of
//! numbers and identifiers, the reserved names and the mapping to the term
//! core, real sets and values, is stated in `docs/semantics.md`; the limits,
//! charges, spans and errors of the parser are stated in the component
//! contract, `docs/components/syntax/contract.md`.
//!
//! ```
//! use kalyx::context::CancelFlag;
//! use kalyx::real_roots::format_number_field;
//! use kalyx::syntax::{
//!     parse, parse_binding, parse_condition, parse_field_element, parse_literal,
//!     parse_number_field, parse_real_set, parse_scope,
//! };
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
//! let set = parse_real_set("union(Iic(-1), Ioo(0, root(x^2 - 2, 1)))", &mut context)?;
//! assert_eq!(
//!     set.format_display(&mut context)?,
//!     "union(Iic(-1), Ioo(0, root(-2 + x^2, 1)))"
//! );
//! let field = parse_number_field("field(x^2 + 1, 1)", &mut context)?;
//! assert_eq!(format_number_field(&field, &mut context)?, "field(1 + x^2, 1)");
//! let elem = parse_field_element("field_element(field(x^2 + 1, 1), a^(-1))", &mut context)?;
//! assert_eq!(
//!     elem.format_display(&mut context)?,
//!     "field_element(field(1 + x^2, 1), -a)"
//! );
//! let value = parse_literal(r#"{b: [1 + 1, "two"], a: true}"#, &mut context)?;
//! assert_eq!(
//!     value.display(&mut context)?,
//!     r#"record(a: true, b: list(2, "two"))"#
//! );
//!
//! let error = parse("2^(1/2)", &mut context).unwrap_err();
//! assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::NonIntegerExponent));
//! assert_eq!(error.span(), Span::new(2, 7));
//! let error = parse("foo(x)", &mut context).unwrap_err();
//! assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
//! assert_eq!(error.span(), Span::new(0, 3));
//! let error = parse_literal("[1, 2] + 1", &mut context).unwrap_err();
//! assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
//! assert_eq!(error.span(), Span::new(0, 6));
//! # Ok::<(), kalyx::Error>(())
//! ```

mod build;
pub(crate) use build::{SyntaxElement, SyntaxTerms, build_complex_root, build_real_root};
mod calls;
pub use calls::UserCallTable;
pub(crate) mod commands;
#[cfg(test)]
mod keyword_tests;
mod lexer;
#[cfg(test)]
mod literal_tests;
mod parser;
#[cfg(test)]
mod program_tests;
mod string;
#[cfg(test)]
mod tests;
pub(crate) mod tree;

pub(crate) use tree::SyntaxTree;

use parser::SyntaxProgramStep;
use tree::program::SyntaxProgramTree;

use crate::assumptions::Assumptions;
use crate::coefficient::NumberField;
use crate::program::{CompiledCall, CompiledExpr, CompiledFunction, CompiledProgram};
use crate::real_roots::FieldElement;
use crate::real_sets::RealSet;
use crate::term::Term;
use crate::value::Value;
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
///   argument outside a function's domain, for a non-integer or negative
///   `derivative` order, and for `root` or `croot` when the first argument is
///   no polynomial of positive degree with rational coefficients or the index
///   is not that of a root;
/// - `Fault(UnknownSymbol)` when the term of the first argument of `root` or
///   `croot` has more than one free symbol, whether it is a polynomial or not;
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
/// A `!` before a property states that it does not hold, and `&` joins the
/// properties of one fact, so `x: real & !integer` is the same scope as
/// `x: real, x: !integer`. The properties are applied from left to right.
/// Of the public functions of this module, only this one, [`parse_literal`],
/// [`parse_user_function`], [`parse_program`] and [`parse_call`] read a `:`.
/// This one alone reads `&` and a `!` that no `=` follows; `!=` is one token.
///
/// # Errors
///
/// - `Fault(Syntax)` for empty input, trailing commas, missing `:`, missing or
///   unknown property names, a second `!` before a property, or unexpected
///   tokens;
/// - `Fault(Unsupported)` for a reserved symbol name (`pi`, `i`, `undefined`);
/// - `Fault(ContradictoryAssumptions)` when no number has all the properties of
///   a symbol, as in `x: positive, x: negative` and `x: !complex`, carrying the
///   span from the start of the fact to the end of the first property that
///   leaves none;
/// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn parse_scope(source: &str, context: &mut Context) -> Result<Assumptions> {
    let facts = parser::read_scope(source, context)?;
    build::build_scope(source, &facts, context)
}

/// The canonical real set of `source`.
///
/// `source` is read in the `set_input` grammar of `docs/semantics.md`:
/// `reals()`, `union()` or `union(I1, I2, ...)`, or a single interval
/// constructor `Icc(a, b)`, `Ico(a, b)`, `Ioc(a, b)`, `Ioo(a, b)`, `Ici(a)`,
/// `Iic(b)`, `Ioi(a)` or `Iio(b)`, where each endpoint is a ground real
/// algebraic value expression (evaluated via
/// [`crate::real_roots::evaluate_algebraic_term`]). Bracket notation such as
/// `[0, 1)` and bare names such as `inf` and `empty` are not part of the
/// grammar and fail with `Fault(Syntax)`.
///
/// Reading and building remain strictly separated: all syntax errors, unknown
/// constructors, wrong arities, nested `union`/`reals` inside `union(...)`,
/// trailing commas and parser limits fail during reading before any endpoint
/// expression or interval is evaluated.
///
/// # Errors
///
/// - `Fault(Syntax)` for input outside `set_input`, including unknown set or
///   interval constructors, arity mismatches, nested `union(...)` or `reals()`
///   inside `union(...)`, trailing commas, bracket notation, and bare `inf` or
///   `empty`;
/// - `Fault(Unsupported)` for a reserved name in a symbol-name slot of an
///   endpoint expression;
/// - `Fault(InvalidInterval)` when a finite interval has `lower > upper`,
///   carrying the byte span of that interval call;
/// - `Fault(UnknownSymbol)` when an endpoint expression contains an unbound
///   symbol, or when the term of the first argument of a `root` or `croot` in
///   it has more than one free symbol;
/// - `Fault(OutsideDomain)`, `Fault(NonIntegerExponent)`, and
///   `Fault(DivisionByZero)` from building or evaluating an endpoint
///   expression;
/// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn parse_real_set(source: &str, context: &mut Context) -> Result<RealSet> {
    let mark = context.mark();
    let result = parse_real_set_inner(source, context);
    context.restore(mark);
    result
}

/// Runs Stage 1 reading and Stage 2 building for [`parse_real_set`].
fn parse_real_set_inner(source: &str, context: &mut Context) -> Result<RealSet> {
    let set_tree = parser::read_real_set(source, context)?;
    build::build_real_set(source, set_tree, context)
}

/// The embedded number field of `source`.
///
/// `source` is read in the `field_input` grammar of `docs/semantics.md`:
/// `field(p, k)`, where `p` is a univariate irreducible rational polynomial in
/// one local variable and `k` is a 0-based canonical complex embedding index
/// (`0 <= k < deg(p)`). `field` remains an ordinary symbol in `input` value
/// position.
///
/// Reading and building remain strictly separated: all syntax errors, wrong
/// arities, trailing commas, and parser limits fail during reading before any
/// polynomial or embedding index is built or factored.
///
/// # Errors
///
/// - `Fault(Syntax)` for input outside `field_input`, including heads other
///   than `field`, arity mismatches, trailing commas, and trailing tokens;
/// - `Fault(Unsupported)` for a reserved name in a symbol-name slot of `p` or
///   `k`;
/// - `Fault(UnknownSymbol)` when the term of the first argument of a `root` or
///   `croot` in `p` or `k` has more than one free symbol;
/// - `Fault(NotPolynomial)` when `p` is not a univariate rational polynomial;
/// - `Fault(OutsideDomain)` when `p` is constant, multivariate, reducible, or
///   has repeated factors, or when `k` is not a non-negative integer below
///   `deg(p)`;
/// - `Fault(NonIntegerExponent)` and `Fault(DivisionByZero)` from building `p`
///   or `k`;
/// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn parse_number_field(source: &str, context: &mut Context) -> Result<NumberField> {
    let mark = context.mark();
    let result = parse_number_field_inner(source, context);
    context.restore(mark);
    result
}

/// Runs Stage 1 reading and Stage 2 building for [`parse_number_field`].
fn parse_number_field_inner(source: &str, context: &mut Context) -> Result<NumberField> {
    let field_tree = parser::read_number_field(source, context)?;
    build::build_number_field(source, field_tree, context)
}

/// The self-contained number-field element of `source`.
///
/// `source` is read in the `element_input` grammar of `docs/semantics.md`:
/// `field_element(field(p, k), e)`, where `field(p, k)` is a valid embedded
/// number field and `e` is a rational expression in the local generator `a`.
/// Any free symbol other than `a` in the canonical term of `e` fails with
/// `Fault(UnknownSymbol)` (consistent with [`parse_real_set`] and
/// [`FieldElement::from_term`], so expressions whose foreign symbols cancel
/// during term canonicalization such as `a + b - b`, `0*b`, and `b^0` reduce
/// to `a`, `0`, and `1`, whereas `0*b^(-1)` retains its negative-power witness
/// and fails with `Fault(UnknownSymbol)`). Both `field` and `field_element`
/// remain ordinary symbols in `input` value position.
///
/// Reading and building remain strictly separated: all syntax errors, wrong
/// arities, missing `field(...)` head, trailing commas, and parser limits fail
/// during reading before any field or element expression is built or reduced.
///
/// # Errors
///
/// - `Fault(Syntax)` for input outside `element_input`, including heads other
///   than `field_element`, a first argument other than `field(...)`, arity
///   mismatches, trailing commas, and trailing tokens;
/// - `Fault(Unsupported)` for a reserved name in a symbol-name slot of `p`,
///   `k`, or `e`;
/// - `Fault(UnknownSymbol)` when the canonical term of `e` contains any free
///   symbol other than `a`, or when the term of the first argument of a `root`
///   or `croot` in `p`, `k` or `e` has more than one free symbol;
/// - `Fault(NotPolynomial)` when `p` is not a univariate rational polynomial;
/// - `Fault(OutsideDomain)` when `field(p, k)` is outside domain or `e`
///   contains a constant (`pi`, `i`), condition, or call;
/// - `Fault(NonIntegerExponent)` and `Fault(DivisionByZero)` from building or
///   inverting in the field;
/// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn parse_field_element(source: &str, context: &mut Context) -> Result<FieldElement> {
    let mark = context.mark();
    let result = parse_field_element_inner(source, context);
    context.restore(mark);
    result
}

/// Runs Stage 1 reading and Stage 2 building for [`parse_field_element`].
fn parse_field_element_inner(source: &str, context: &mut Context) -> Result<FieldElement> {
    let element_tree = parser::read_field_element(source, context)?;
    build::build_field_element(source, element_tree, context)
}

/// The value of the literal `source`.
///
/// `source` is read in the `literal_input` grammar of `docs/semantics.md`: a
/// list `[a, b]` or `list(a, b)`, a tuple `(a, b)`, `(a,)`, `()` or
/// `tuple(a, b)`, a record `{name: a}` or `record(name: a)`, a map `{1: a}`,
/// `{}` or `map(1: a)`, a string `"text"`, a truth value `true` or `false`, or
/// an expression, and the same inside each container. The two ways of writing
/// a container give the same value. The first key between braces decides
/// between a record and a map, and `true` and `false` are keys of a map there:
/// a record with a field of such a name is written `record(true: a)`, and the
/// empty record `record()`.
///
/// An expression gives a value of the kind `term`, built by the rules of
/// [`parse`]: `pi` and `i` are constants, and `undefined` fails when it is
/// evaluated. Apart from these three and from `true` and `false`, every name
/// in it that is no head of a call is a symbol, whatever is bound to it
/// elsewhere.
///
/// Reading and building remain strictly separated: every syntax error, every
/// repeated key and every limit of the parser fails during reading, before any
/// element is built. The elements are then built from left to right, and the
/// first error is returned. The cost of a container itself is checked when it
/// opens, before its elements are built.
///
/// Every error carries the byte span of the text that caused it, such as the
/// second of two equal keys, or `[1, 2]` in `[1, 2] + 1`. The section "Spans"
/// of `docs/components/syntax/contract.md` states the place of each error.
///
/// # Errors
///
/// - `Fault(Syntax)` for input outside `literal_input`, including unknown call
///   heads, arity mismatches, duplicate binding variables in `substitute`,
///   malformed strings, tokens that are no key where a key stands, and
///   trailing commas other than that of `(a,)`;
/// - `Fault(InvalidBinding)` for a key that the same record or map has
///   already;
/// - `Fault(Unsupported)` when the evaluation of an expression reaches a truth
///   value, a string or a collection, which is no operand or argument of a
///   term, and for a reserved name in a symbol-name slot. The conditions
///   `true` and `false` are no such truth values, and a `piecewise` whose
///   condition is decided evaluates only its chosen branch;
/// - `Fault(OutsideDomain)` when `undefined` is evaluated, for an exact
///   argument outside a function's domain, for a `derivative` order that is no
///   non-negative integer, and for `root` or `croot` when the first argument
///   is no polynomial of positive degree with rational coefficients or the
///   index is not that of a root;
/// - `Fault(UnknownSymbol)` when the term of the first argument of `root` or
///   `croot` has more than one free symbol, whether it is a polynomial or not;
/// - `Fault(NonIntegerExponent)` for an exponent that is not an integer
///   constant, and `Fault(DivisionByZero)` for a division by zero or a
///   negative power of zero;
/// - `ResourceLimit` naming `max_input_bytes` for the length of `source`,
///   `max_depth` for the depth of its syntax, for a term, and for the
///   containers around a term and the depth of the term together, `max_nodes`
///   for its syntax nodes, `max_nodes` and `max_storage_bytes` for a term, for
///   the computation of a `root` or `croot`, and for the cost of the value,
///   `max_integer_bits` for an integer, `max_exponent` for an exponent, a
///   degree, an order or an index, `max_frames` for isolating the roots of the
///   polynomial of `root` or `croot` or factoring it, or `max_work`. The
///   computation of a `root` or `croot` can exceed a limit that its text and
///   its value respect;
/// - `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn parse_literal(source: &str, context: &mut Context) -> Result<Value> {
    let mark = context.mark();
    let result = parse_literal_inner(source, context);
    context.restore(mark);
    result
}

/// Runs Stage 1 reading and Stage 2 building for [`parse_literal`].
fn parse_literal_inner(source: &str, context: &mut Context) -> Result<Value> {
    let tree = parser::read_literal(source, context)?;
    Value::from_literal(source, tree, context)
}

/// The expression `source`, which may call the functions of `user_calls`.
///
/// `source` is read in the `input` grammar of `docs/semantics.md`, with the
/// calls `f(a, b)` of user functions that [`UserCallTable`] describes. With an
/// empty table, the reading is that of [`parse`], with the same errors and the
/// same charges.
///
/// The expression is compiled, not evaluated, so `1/0` is one. Compiling checks
/// the depth of the expression against `max_depth` and the count of its nodes
/// against `max_nodes`, and charges one unit per node. The depth is often
/// greater than that of the syntax, since each operation is a level of its own:
/// `1^2*3 + 1` has the syntax depth 2 and the depth 4. So this function can
/// fail with `ResourceLimit` on a source that [`parse`] admits: under a
/// `max_depth` of 3, [`parse`] evaluates `1^2*3 + 1` to 4.
///
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::syntax::{UserCallTable, parse_with_calls};
/// use kalyx::{Context, ErrorKind, FaultKind, Limits, Span};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let mut calls = UserCallTable::new();
/// calls.insert("area", 2);
///
/// let compiled = parse_with_calls("area(x, 1/0) + sin(x)", &calls, &mut context)?;
/// assert_eq!(compiled, parse_with_calls("area(x,1/0)+(sin(x))", &calls, &mut context)?);
///
/// let error = parse_with_calls("area(x)", &calls, &mut context).unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
/// assert_eq!(error.span(), Span::new(0, 7));
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// Every error carries the byte span of the text that caused it, and an error
/// of the reading comes before one of the compiling.
///
/// - `Fault(Syntax)` for input outside the grammar, including a call of a name
///   that is neither a built-in head nor a user function that the input may
///   call, wrong numbers of arguments, and duplicate binding variables in
///   `substitute`;
/// - `Fault(Unsupported)` for a reserved name (`pi`, `i`, `undefined`) in a
///   symbol-name slot;
/// - `ResourceLimit` naming `max_input_bytes` for the length of `source`,
///   `max_depth` for the depth of its syntax and of the expression,
///   `max_nodes` for its syntax nodes and for those of the expression,
///   `max_integer_bits` for a number, or `max_work`;
/// - `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn parse_with_calls(
    source: &str,
    user_calls: &UserCallTable,
    context: &mut Context,
) -> Result<CompiledExpr> {
    let mark = context.mark();
    let result = match read_tree_with_calls(source, user_calls, context) {
        Ok(tree) => CompiledExpr::from_tree(source, tree, context),
        Err(error) => Err(error),
    };
    context.restore(mark);
    result
}

/// The user function that `source` defines, which may call the functions of
/// `user_calls`.
///
/// `source` is read in the `fn_input` grammar of
/// `docs/components/syntax/contract.md`: `fn name(a, b) = expression`, whose
/// body is an expression of the `input` grammar, or `fn name(a, b) := { ... }`,
/// whose body is a block of the grammar of programs. The calls of user
/// functions in a body are those that [`UserCallTable`] describes, so a
/// parameter hides the function of the table with its name: with `g` in the
/// table, `fn h(g) = g(1)` fails with `Syntax` at the second `g`.
///
/// The definition is compiled, not run, with the limits and the charges of
/// [`parse_with_calls`]; the function and each parameter are one node each.
///
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::syntax::{UserCallTable, parse_user_function};
/// use kalyx::{Context, ErrorKind, FaultKind, Limits, Span};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let calls = UserCallTable::new();
///
/// let mean = parse_user_function("fn mean(a, b) = (a + b)/2", &calls, &mut context)?;
/// assert_eq!(mean.name(), "mean");
/// assert_eq!(mean.params(), ["a", "b"]);
/// parse_user_function("fn last(x) := { let y = x^2; return y }", &calls, &mut context)?;
///
/// let error = parse_user_function("fn sin(x) = x", &calls, &mut context).unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
/// assert_eq!(error.span(), Span::new(3, 6));
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// As [`parse_with_calls`], with `Fault(Syntax)` for input outside `fn_input`,
/// and also:
///
/// - `Fault(InvalidBinding)` for a function under a built-in name that is not
///   reserved, for a parameter with the name of the function or of an earlier
///   parameter, and for a key that the same record or map has already;
/// - `Fault(Unsupported)` for a reserved name as that of a function, of a
///   parameter, of a `let` or of a `for`, or after `call`, and for a `run` of
///   a command that a program may not run.
pub fn parse_user_function(
    source: &str,
    user_calls: &UserCallTable,
    context: &mut Context,
) -> Result<CompiledFunction> {
    let mark = context.mark();
    let result = match read_user_function_tree(source, user_calls, context) {
        Ok(tree) => CompiledFunction::from_tree(source, tree, context),
        Err(error) => Err(error),
    };
    context.restore(mark);
    result
}

/// The program `source`, which may call the functions of `user_calls`.
///
/// `source` is read in the `program_input` grammar of
/// `docs/components/syntax/contract.md`: `program { ... }` or `{ ... }`, a
/// block of one or more statements with a `;` between two of them. A statement
/// is a value, `let name = value`, a local function,
/// `for name in value do { ... }`, or, as the last one of its block,
/// `return value` or `if condition then { ... } else { ... }`. A value is a
/// call form `call name(...)`, a command `run name(...)`, or an expression or a
/// literal of the `literal_input` grammar of [`parse_literal`], with the calls
/// `f(a, b)` of user functions that [`UserCallTable`] describes.
///
/// The program is compiled, not run, with the limits and the charges of
/// [`parse_with_calls`]. The program, each block and each statement are one
/// node each, as are a call form, a command and a word in one. A block, a local
/// function, a call form and a command are a level each, and a statement is
/// none, so the number of statements does not matter to the depth.
///
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::syntax::{UserCallTable, parse_program};
/// use kalyx::{Context, ErrorKind, FaultKind, Limits, Span};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let calls = UserCallTable::new();
///
/// parse_program(
///     "program {
///          fn half(x) := { return x/2 };
///          for k in [1, 2, 3] do { call half(k) };
///          if run col-equal(s, []) then { true } else { \"no\" }
///      }",
///     &calls,
///     &mut context,
/// )?;
///
/// let error = parse_program("{ return 1; 2 }", &calls, &mut context).unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
/// assert_eq!(error.span(), Span::new(10, 11));
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// As [`parse_user_function`], with `Fault(Syntax)` for input outside
/// `program_input`.
pub fn parse_program(
    source: &str,
    user_calls: &UserCallTable,
    context: &mut Context,
) -> Result<CompiledProgram> {
    let mark = context.mark();
    let result = match read_program_tree(source, user_calls, context) {
        Ok(tree) => CompiledProgram::from_tree(source, tree, context),
        Err(error) => Err(error),
    };
    context.restore(mark);
    result
}

/// The call `source` of a user function, whose arguments may call the functions
/// of `user_calls`.
///
/// `source` is read in the `call_input` grammar of
/// `docs/components/syntax/contract.md`: `call name(a, b)`, where each argument
/// is a value as in [`parse_program`]. The table need not hold the function
/// that is called; when it does, the number of arguments must be that of the
/// table. The call is compiled, not run, with the limits and the charges of
/// [`parse_program`].
///
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::syntax::{UserCallTable, parse_call};
/// use kalyx::{Context, ErrorKind, FaultKind, Limits, Span};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let mut calls = UserCallTable::new();
/// calls.insert("mix", 2);
///
/// let call = parse_call("call mix([1, 2], call other(3))", &calls, &mut context)?;
/// assert_eq!(call.name(), "mix");
///
/// let error = parse_call("call mix(1)", &calls, &mut context).unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
/// assert_eq!(error.span(), Span::new(5, 11));
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// As [`parse_with_calls`], with `Fault(Syntax)` for input outside
/// `call_input`, such as `call sin(1)`, and also:
///
/// - `Fault(InvalidBinding)` for a key that the same record or map has already;
/// - `Fault(Unsupported)` for a reserved name after `call`, and for a `run` of
///   a command that a program may not run.
pub fn parse_call(
    source: &str,
    user_calls: &UserCallTable,
    context: &mut Context,
) -> Result<CompiledCall> {
    let mark = context.mark();
    let result = match read_call_tree(source, user_calls, context) {
        Ok(tree) => CompiledCall::from_tree(source, tree, context),
        Err(error) => Err(error),
    };
    context.restore(mark);
    result
}

/// Parses `source` under `input` into a postorder syntax tree without building terms.
pub(crate) fn read_tree(source: &str, context: &mut Context) -> Result<tree::SyntaxTree> {
    parser::read(source, context)
}

/// Parses `source` under `condition_input` into a postorder syntax tree without building terms.
pub(crate) fn read_condition_tree(source: &str, context: &mut Context) -> Result<SyntaxTree> {
    parser::read_condition(source, context)
}

/// Reads `source` under `literal_input`, optionally recognizing calls of the
/// user functions of `calls`, into a postorder syntax tree without building
/// values.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "awaits its use by the collection commands")
)]
pub(crate) fn read_literal_tree(
    source: &str,
    calls: Option<&UserCallTable>,
    context: &mut Context,
) -> Result<SyntaxTree> {
    parser::read_literal_with_calls(source, calls, context)
}

/// Reads `source` under `input`, where it may call the user functions of
/// `calls`, into a postorder syntax tree without building terms.
pub(crate) fn read_tree_with_calls(
    source: &str,
    calls: &UserCallTable,
    context: &mut Context,
) -> Result<SyntaxTree> {
    parser::read_with_calls(source, calls, context)
}

/// Reads `source` under `fn_input`, the definition of a user function that may
/// call the user functions of `calls`, into its syntax tree.
pub(crate) fn read_user_function_tree(
    source: &str,
    calls: &UserCallTable,
    context: &mut Context,
) -> Result<SyntaxProgramTree> {
    parser::read_program(source, SyntaxProgramStep::Definition, calls, context)
}

/// Reads `source` under `program_input`, a program that may call the user
/// functions of `calls`, into its syntax tree.
pub(crate) fn read_program_tree(
    source: &str,
    calls: &UserCallTable,
    context: &mut Context,
) -> Result<SyntaxProgramTree> {
    parser::read_program(source, SyntaxProgramStep::Program, calls, context)
}

/// Reads `source` under `call_input`, a call form whose arguments may call the
/// user functions of `calls`, into its syntax tree.
pub(crate) fn read_call_tree(
    source: &str,
    calls: &UserCallTable,
    context: &mut Context,
) -> Result<SyntaxProgramTree> {
    parser::read_program(source, SyntaxProgramStep::Call, calls, context)
}

#[cfg(test)]
mod read_literal_tree_tests {
    use super::literal_tests::{node_text, place};
    use super::parser::read_literal;
    use super::tests::{check_postorder, context};
    use super::{SyntaxTree, UserCallTable, read_literal_tree};
    use crate::context::CancelFlag;
    use crate::{Context, ErrorKind, FaultKind, Limits};

    fn shown(source: &str, tree: &SyntaxTree) -> String {
        node_text(source, &tree.nodes, tree.nodes.len() - 1)
    }

    fn syntax(start: usize, end: usize) -> (ErrorKind, usize, usize) {
        (ErrorKind::Fault(FaultKind::Syntax), start, end)
    }

    #[test]
    fn read_literal_tree_without_calls_matches_read_literal() {
        let inputs = [
            "true",
            "false",
            r#""hello\n""#,
            "[1, 2 + x, true]",
            "(1,)",
            r#"{a: [1, 2], b: "ok"}"#,
            r#"{1: "one", true: 2}"#,
            "sin(x) + 1",
        ];
        for source in inputs {
            let mut expected_ctx = context();
            let expected = read_literal(source, &mut expected_ctx).unwrap();
            let mut actual_ctx = context();
            let actual = read_literal_tree(source, None, &mut actual_ctx).unwrap();
            check_postorder(source, &actual.nodes);
            assert_eq!(shown(source, &actual), shown(source, &expected), "{source}");
            assert_eq!(actual_ctx.work_used(), expected_ctx.work_used(), "{source}");
        }
    }

    #[test]
    fn read_literal_tree_recognizes_user_calls_and_checks_arity() {
        let mut calls = UserCallTable::new();
        calls.insert("f", 2);

        let container_source = r#"[f(1, "a"), record(k: f(x, true))]"#;
        let mut ctx = context();
        let container_tree = read_literal_tree(container_source, Some(&calls), &mut ctx).unwrap();
        check_postorder(container_source, &container_tree.nodes);
        let container_rendered = shown(container_source, &container_tree);
        assert!(
            container_rendered.contains("user f "),
            "{container_rendered}"
        );

        let expr_source = "f(1, x) + 1";
        let mut expr_ctx = context();
        let expr_tree = read_literal_tree(expr_source, Some(&calls), &mut expr_ctx).unwrap();
        check_postorder(expr_source, &expr_tree.nodes);
        let expr_rendered = shown(expr_source, &expr_tree);
        assert!(expr_rendered.contains("user f "), "{expr_rendered}");

        // Without a call table, or with an empty one, `f(...)` is an unknown call head.
        let err_none = read_literal_tree("f(1, 2)", None, &mut context()).unwrap_err();
        assert_eq!(place(&err_none), syntax(0, 1));
        let empty = UserCallTable::new();
        let err_empty = read_literal_tree("f(1, 2)", Some(&empty), &mut context()).unwrap_err();
        assert_eq!(place(&err_empty), syntax(0, 1));

        // Wrong arity against the call table fails with Syntax.
        let err_arity = read_literal_tree("[f(1)]", Some(&calls), &mut context()).unwrap_err();
        assert_eq!(err_arity.kind(), ErrorKind::Fault(FaultKind::Syntax));

        // Built-in collection constructors remain constructors even if the table holds a name.
        let mut built_in = UserCallTable::new();
        built_in.insert("list", 1);
        let list_source = "list(1, 2)";
        let list_tree = read_literal_tree(list_source, Some(&built_in), &mut context()).unwrap();
        assert!(shown(list_source, &list_tree).starts_with("list "));
    }

    #[test]
    fn read_literal_tree_malformed_string_fails_before_first_charge() {
        let flag = CancelFlag::new();
        flag.cancel();
        let mut ctx = Context::new(Limits::new(), flag.clone());
        let err = read_literal_tree("\"a", None, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
        assert_eq!(ctx.work_used(), 0);

        let mut ctx_open = Context::new(Limits::new(), flag);
        let err_open = read_literal_tree("[\"a", None, &mut ctx_open).unwrap_err();
        assert_eq!(err_open.kind(), ErrorKind::Cancelled);
    }
}
