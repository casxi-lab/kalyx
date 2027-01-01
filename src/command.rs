//! The command entry: one request in, one outcome out, and the line bytes of
//! the outcome.
//!
//! A [`Request`] names an operation, the variable of the operation, the input
//! text, its table of further [`Operand`]s and the versions that its outcome
//! echoes, with the [`Settings`] of the request. [`execute`] runs it under the
//! caller's [`Context`], which carries the limits, the deadline and the
//! cancellation probe of the request, and returns an [`Outcome`]: the
//! versions of the request and its structured result, an [`Answer`] or a
//! mathematical state, or the [`Error`] that ended it. The entry never
//! chooses a process exit code. [`serialize`] writes an outcome as one line
//! of bytes, charging every byte to the context before it is written; it is
//! the only output format of the library.
//!
//! The operations are found by name in one dispatch table:
//!
//! - `eval` evaluates a closed input to its canonical term;
//! - `expand` expands the input as a polynomial in the variable of the
//!   request and returns it as a term;
//! - `diff` returns the derivative of that polynomial by the variable;
//! - `divrem` divides the input polynomial by `divisor` and returns the
//!   quotient and remainder as [`Answer::Divrem`];
//! - `gcd` returns the monic greatest common divisor of the input and `right`
//!   over $\mathbb{Q}[x]$;
//! - `gcdex` returns the lowest-degree Bézout cofactors and monic greatest
//!   common divisor of the input and `right` as [`Answer::Gcdex`];
//! - `resultant` returns the Sylvester resultant of the input and `right`;
//! - `discriminant` returns the discriminant of the input polynomial;
//! - `compose` returns the composition of the input polynomial with `inner`;
//! - `squarefree` returns the Yun square-free decomposition of the input
//!   polynomial as [`Answer::Squarefree`];
//! - `roots` isolates the distinct real roots of the input polynomial as
//!   [`Answer::Roots`];
//! - `count-roots` counts distinct and multiplicity-weighted real roots in
//!   `[lower, upper]` (defaulting to unbounded) as [`Answer::RootCount`];
//! - `refine` isolates and refines all real root intervals of the input
//!   polynomial to at most `width` as [`Answer::Roots`];
//! - `fexpr` builds a [`FunctionValue`] from the input and optional `scope`
//!   operand as [`Answer::FunctionValue`];
//! - `simplify` canonicalizes the input in the term core without removing
//!   negative-exponent witnesses, and in a session also returns a stored value
//!   that the input names, such as a list of roots;
//! - `factor` computes the complete factorization of the input polynomial over
//!   $\mathbb{Q}[x]$ as [`Answer::Factorization`];
//! - `apart` computes the partial fraction decomposition of the input
//!   univariate rational function over $\mathbb{Q}$ as
//!   [`Answer::PartialFractions`];
//! - `f-refine` builds a [`FunctionValue`] from the input and optional
//!   `scope` operand and applies scoped local normalization via
//!   [`FunctionValue::refine`], returning [`Answer::FunctionValue`];
//! - `ask` queries whether the canonical [`Term`] of the input satisfies the
//!   required `property` under an optional `scope`, returning
//!   [`Answer::Query`];
//! - `f-ask` builds a [`FunctionValue`] from the input and optional
//!   `scope` without rewriting and queries its canonical term against the
//!   required `property`, returning [`Answer::Query`] with its domain condition,
//!   which also says where a negative power that the term writes has no value;
//! - `poly-ring` constructs a multivariate polynomial ring over $\mathbb{Q}$
//!   from required `variables` and `monomial_order`, returning
//!   [`Answer::MultivariateRing`];
//! - `mpoly` expands the input into a multivariate polynomial in the specified
//!   ring and returns [`Answer::MultivariatePolynomial`];
//! - `mdiv` performs ordered multivariate polynomial division by repeatable
//!   `divisor` operands and returns [`Answer::MultivariateDivision`];
//! - `mgcd` computes the monic multimodular greatest common divisor of the
//!   input and `right`, returning [`Answer::MultivariatePolynomial`];
//! - `mfactor` computes the complete multivariate factorization of the input
//!   over $\mathbb{Q}$ and returns [`Answer::MultivariateFactorization`];
//! - `mp-at` evaluates the input polynomial at repeatable rational `value`
//!   operands and returns the rational result as [`Answer::Term`];
//! - `msubs` simultaneously substitutes repeatable `binding` (`name = expr`)
//!   operands into the input polynomial and returns
//!   [`Answer::MultivariatePolynomial`];
//! - `mdiff` computes the partial derivative of the input polynomial with
//!   respect to the request's `variable` and returns
//!   [`Answer::MultivariatePolynomial`];
//! - `f-diff` differentiates a [`FunctionValue`] built from the input and
//!   optional `scope` operand with respect to the request's `variable`
//!   at optional `order` (default `1`), returning [`Answer::FunctionValue`];
//! - `rat-diff` computes the exact derivative of a univariate rational
//!   function over $\mathbb{Q}$ with respect to the request's `variable`,
//!   returning [`Answer::RationalFunction`];
//! - `f-series` expands a [`FunctionValue`] built from the input and optional
//!   `scope` operand as a truncated Taylor or Laurent series in the
//!   request's `variable` about the closed `center` operand up to remainder
//!   order `order`, returning [`Answer::Series`];
//! - `alg` evaluates a closed real algebraic expression to its canonical
//!   [`RealAlgebraic`] value, returning [`Answer::RealAlgebraic`];
//! - `alg-root` selects the 0-based ascending distinct real root `index` of
//!   the input polynomial in `variable`, returning [`Answer::RealAlgebraic`];
//! - `radical` computes the real-branch `degree`-th root of a closed real
//!   algebraic expression, returning [`Answer::RealAlgebraic`];
//! - `alg-compare` compares two closed real algebraic expressions (`input` and
//!   `right`) and returns `-1`, `0`, or `1` as [`Answer::Term`];
//! - `minpoly` returns the monic irreducible minimal polynomial of a closed
//!   real algebraic expression in `variable` as [`Answer::Term`];
//! - `alg-at` evaluates a univariate rational function in `variable` at a
//!   closed real algebraic `point` (preserving denominator and removable-hole
//!   domain conditions), returning [`Answer::RealAlgebraic`];
//! - `f-subs` builds a [`FunctionValue`] from the input and optional
//!   `scope` operand and simultaneously substitutes zero or more `binding`
//!   (`name = expr`) operands via [`FunctionValue::substitute`], converting
//!   replaced-symbol assumptions into conditions and returning
//!   [`Answer::FunctionValue`];
//! - `subs` simultaneously substitutes one or more `binding` (`name = expr`)
//!   operands into the canonical [`Term`] of the input via
//!   [`crate::functions::substitute_term`], returning [`Answer::Term`];
//! - `at` builds a univariate [`RationalFunction`] in the request's `variable`
//!   from the input, checks its preserved domain conditions before evaluating
//!   at the required rational `point` operand, and returns [`Answer::Term`];
//! - `complex` evaluates a closed complex algebraic expression to its canonical
//!   [`ComplexAlgebraic`] value, returning [`Answer::ComplexAlgebraic`];
//! - `complex-roots` isolates all distinct complex roots of the input
//!   polynomial in `variable` with multiplicities, returning
//!   [`Answer::ComplexRoots`];
//! - `complex-root` selects the 0-based `(Re, Im)` ascending distinct complex
//!   root `index` of the input polynomial in `variable`, returning
//!   [`Answer::ComplexAlgebraic`];
//! - `conjugate` returns the complex conjugate of a closed complex algebraic
//!   expression as [`Answer::ComplexAlgebraic`];
//! - `norm2` returns the squared modulus of a closed complex algebraic
//!   expression as [`Answer::RealAlgebraic`];
//! - `principal-root` computes the principal `degree`-th root (`Arg in (-pi, pi]`)
//!   of a closed complex algebraic expression, returning
//!   [`Answer::ComplexAlgebraic`];
//! - `complex-minpoly` returns the monic irreducible minimal polynomial of a
//!   closed complex algebraic expression in `variable` as [`Answer::Term`];
//! - `complex-at` evaluates a univariate rational function in `variable` at a
//!   closed complex algebraic `point` (preserving excluded-domain checks),
//!   returning [`Answer::ComplexAlgebraic`];
//! - `complex-equal` tests exact equality of two closed complex algebraic
//!   expressions (`input` and `right`), returning [`Answer::Query`] with
//!   `Truth` and `Evidence`;
//! - `complex-real` projects the real part of a closed complex algebraic
//!   expression to [`Answer::RealAlgebraic`];
//! - `complex-imag` projects the imaginary part of a closed complex algebraic
//!   expression to [`Answer::RealAlgebraic`];
//! - `ineq` solves a univariate real inequality or boolean condition in
//!   `variable`, returning [`Answer::RealRelation`];
//! - `interval` reads a single real interval in `set_input` syntax and returns
//!   its canonical [`RealSet`] as [`Answer::RealSet`];
//! - `set` reads a real set in `set_input` syntax and returns its canonical
//!   [`RealSet`] as [`Answer::RealSet`];
//! - `set-union` returns the canonical union of `input` and `right` as
//!   [`Answer::RealSet`];
//! - `set-intersect` returns the canonical intersection of `input` and `right`
//!   as [`Answer::RealSet`];
//! - `set-difference` returns the canonical set difference of `input` minus
//!   `right` as [`Answer::RealSet`];
//! - `set-complement` returns the canonical complement of `input` in
//!   $\mathbb{R}$ as [`Answer::RealSet`];
//! - `contains` tests exact membership of a closed real algebraic `point` in
//!   the real set `input`, returning [`Answer::Query`];
//! - `rel-and` solves `input` and `right` in `variable` and returns their
//!   conjunction as [`Answer::RealRelation`];
//! - `rel-or` solves `input` and `right` in `variable` and returns their
//!   disjunction as [`Answer::RealRelation`];
//! - `rel-not` solves `input` in `variable` and returns its domain-preserving
//!   negation as [`Answer::RealRelation`];
//! - `number-field` constructs an embedded number field from the irreducible
//!   univariate polynomial `input` in `variable` and complex algebraic root
//!   `embedding`, returning [`Answer::NumberField`];
//! - `field-element` reduces a generator-`a` expression `input` in the
//!   `field_input` operand `field`, returning [`Answer::FieldElement`];
//! - `field-value` reduces `input` in `field` and evaluates it under the
//!   field's complex embedding, returning [`Answer::ComplexAlgebraic`];
//! - `precision` constructs a [`Precision`] configuration from `input` (`bits`),
//!   required `rounding`, and optional tolerance, guard-bit, and iteration roles
//!   (arities 2, 4, 6, 7), returning [`Answer::Precision`];
//! - `ball` constructs a certified [`RealBall`] (arity 3) or [`ComplexBall`]
//!   (arity 5) from `input` (`bits`) and rational endpoint bounds, returning
//!   [`Answer::RealBall`] or [`Answer::ComplexBall`];
//! - `round` rounds a closed rational `input` to `bits` binary significand
//!   digits under `rounding` (arity 3), returning [`Answer::RoundedReal`];
//! - `approx` evaluates `input` to a certified enclosure under required
//!   `precision`, required `scope`, and repeatable `binding` operands
//!   (arity >= 3), returning [`Answer::RealBall`], [`Answer::ComplexBall`], or
//!   [`Settled::State`];
//! - `session-set` runs the operation that the required role `operation` names,
//!   with that operation's own roles, and binds its value to the required
//!   `name` of the session, returning that value;
//! - `session-get` returns the value bound to the required `name`;
//! - `session-vars` returns the bound names in their byte order as
//!   [`Answer::List`];
//! - `session-clear` removes the binding of the optional `name`, or every
//!   binding, and returns the number removed as [`Answer::Term`];
//! - `assume` adds the facts of the input to the assumptions of the session, or
//!   puts them in their place when the optional `mode` is `replace`, and returns
//!   the assumptions that result as [`Answer::AssumptionScope`];
//! - `assumptions` returns the assumptions of the session, or the repeatable
//!   `scope` operands merged without those, as [`Answer::AssumptionScope`];
//! - `series-coeff` returns the coefficient of the required `power` in the
//!   series whose name in the session is the input, as
//!   [`Answer::FunctionValue`] with the poles of the other coefficients in its
//!   condition;
//! - `col-len` returns the number of characters, elements or entries of a
//!   collection value as [`Answer::Term`];
//! - `col-elem` returns the element of a string, list or tuple at the required
//!   zero-based `position`;
//! - `col-slice` returns the half-open slice `[start, end)` of a string, list
//!   or tuple;
//! - `col-concat` concatenates two strings, two lists or two tuples (`input`
//!   and `right`);
//! - `col-equal` computes three-valued structural equality of `input` and
//!   `right` as [`Answer::Truth`];
//! - `col-field` returns the value of the required identifier `field` of a
//!   record;
//! - `col-lookup` returns the value associated with the required `key` in a
//!   map;
//! - `col-contains` tests whether a map holds an entry for the required `key`,
//!   returning [`Answer::Truth`];
//! - `literal` reads `input` as a literal, collection, string, truth value or
//!   expression and returns its value as its corresponding [`Answer`] variant;
//! - `iter-range` builds a lazy sequence of integers from `input` to `end` in
//!   steps of optional `step` (default `1`) as [`Answer::Iterator`];
//! - `iter-counter` builds an unbounded lazy sequence of integers from `input`
//!   in steps of optional `step` (default `1`) as [`Answer::Iterator`];
//! - `iter-repeat` builds an unbounded lazy sequence repeating `input` as
//!   [`Answer::Iterator`];
//! - `iter-list` builds a lazy sequence of the elements of a list as
//!   [`Answer::Iterator`];
//! - `iter-map` builds a lazy sequence of the results of the user function
//!   `function` for the elements of an iterator as [`Answer::Iterator`];
//! - `iter-filter` builds a lazy sequence of the elements of an iterator for
//!   which the user function `function` gives true as [`Answer::Iterator`];
//! - `iter-zip` builds a lazy sequence of pairs from two iterators (`input`
//!   and `right`) as [`Answer::Iterator`];
//! - `iter-product` builds a lazy Cartesian product of zero or more `source`
//!   lists as [`Answer::Iterator`];
//! - `iter-permutations` builds a lazy sequence of ordered `count`-element
//!   positional choices from a list as [`Answer::Iterator`];
//! - `iter-combinations` builds a lazy sequence of increasing `count`-element
//!   positional choices from a list as [`Answer::Iterator`];
//! - `iter-collect` materializes all elements of a finite iterator as
//!   [`Answer::List`];
//! - `iter-step` advances an iterator by one step and returns a record with
//!   `next`, `status` and optional `value` as [`Answer::Record`];
//! - `encode-value` writes the canonical encoding of the value of `input` in
//!   lowercase hexadecimal digits, as [`Answer::Text`];
//! - `decode-value` reads such a text, a string, and returns the value that it
//!   encodes as its corresponding [`Answer`] variant;
//! - `value-digest` writes the SHA-256 digest of the canonical encoding of the
//!   value of `input` in the same digits, as [`Answer::Text`];
//! - `program` runs the program of `input` and returns its value as its
//!   corresponding [`Answer`] variant, or the [`Settled::State`] in which it ends;
//! - `fn` binds the user function that `input` defines to its name, with the values
//!   that the session gives to its free names, and returns it as
//!   [`Answer::UserFunction`];
//! - `call` calls a user function of the session as `input` says and returns what
//!   it gives, as `program` does;
//! - `rand-stream` makes the random stream of the integer seed `input` with the
//!   generator that the optional `algorithm` names (default `chacha20`), as
//!   [`Answer::RandomStream`];
//! - `rand-fork` derives the stream of the required `label` from the stream
//!   `input`, as [`Answer::RandomStream`];
//! - `rand-int` takes the optional `count` (default `1`) uniform integers between
//!   the required `low` and `high`, both included, from the stream `input`, and
//!   returns a record with `algorithm`, `consumed`, the `stream` after them and the
//!   list `values` as [`Answer::Record`];
//! - `rand-permute` gives the elements of the list `input` in a random order from
//!   the required `stream`, in such a record with the list `value`;
//! - `deps` compiles `input` according to the optional `kind` (`expr`, `fn`,
//!   `program` or `call`; default `expr`) without substituting or evaluating
//!   bindings, and returns the direct session binding names read by it in UTF-8
//!   byte order as [`Answer::List`].
//!
//! `session-set`, `session-get`, `session-vars`, `session-clear`, `assume`,
//! `assumptions`, `series-coeff`, `fn` and `call` need a session and run only through
//! [`Session::execute`](crate::session::Session::execute), which also reads
//! the operands of the other operations with the names that its session binds
//! and adds the assumptions of the session to every `scope`.
//!
//! [`operations`] lists these operations with what each reads of a request,
//! and [`operation`] finds one by its name.
//!
//! An unknown operation, settings other than the default and an entry
//! of the table with a role that the operation does not read fail with
//! `Unsupported`. For an operation that reads the input, an input that is
//! empty or holds only whitespace fails with `Syntax` at the end of the
//! input; an operation that does not read it, such as `poly-ring`, ignores
//! its text. A required role that the table does not hold fails with `Syntax`,
//! without a span.
//!
//! ```
//! use kalyx::command::serialize;
//! use kalyx::context::CancelFlag;
//! use kalyx::{Context, ErrorKind, FaultKind, Limits, Request, Span, execute};
//!
//! let request = Request::new("expand", "x", "(x + 1)^2").with_input_version(7);
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let outcome = execute(&request, &mut context);
//! assert_eq!(outcome.input_version(), 7);
//! let line = serialize(&outcome, &mut context)?;
//! assert_eq!(line, b"value\t7\t0\t0\t1 + 2*x + x^2\n");
//!
//! let request = Request::new("eval", "x", "  ");
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let outcome = execute(&request, &mut context);
//! let error = outcome.result().as_ref().unwrap_err();
//! assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
//! assert_eq!(error.span(), Span::new(2, 2));
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/command/contract.md`, and the bytes of the lines in
//! `docs/semantics.md`.

mod bindings;
mod collection;
mod dependencies;
mod dispatch;
mod encoding;
mod iterator;
mod line;
mod metadata;
mod multivariate;
mod numerical;
mod operands;
mod program;
mod random;
mod session;
#[cfg(test)]
mod tests;
mod values;

pub use line::serialize;
pub use metadata::{OperationMeta, RoleMeta, RolePresence, operation, operations};
pub(crate) use numerical::{format_precision, format_rounded_real};
pub(crate) use program::iterate_alone;
pub(crate) use session::run as run_in_session;

use crate::algebra::{
    Factorization, MultivariateDivision, MultivariateFactorization, PartialFractions,
    RationalFunction, SquarefreeDecomposition,
};
use crate::assumptions::Assumptions;
use crate::coefficient::{NumberField, Rationals};
use crate::context::{Storage, StorageCost};
use crate::functions::{FunctionValue, SeriesExpansion};
use crate::multivariate::{MultivariatePolynomial, MultivariateRing};
use crate::numerical::{ComplexBall, NumericMethod, Precision, RealBall, RoundedReal};
use crate::random::RandomStream;
use crate::real_roots::{
    ComplexAlgebraic, ComplexRoots, FieldElement, RealAlgebraic, RealRoots, RootCount,
};
use crate::real_sets::{RealRelation, RealSet};
use crate::term::Term;
use crate::value::{Binary64Value, ErasedPolynomial, Value};
use crate::{Context, Error, Evidence, FaultKind, Guarantee, Result, Settled, Truth};

/// The settings of a request: the choices that change the meaning of a
/// request, such as the number domain of an evaluation. The default is the
/// current semantics.
///
/// This release has no setting, so the default is the only value, and code
/// outside the library builds it with [`Settings::new`] or
/// [`Settings::default`]. A setting that a later release adds is a new field
/// with a default; a request whose settings are not the default fails with
/// `Unsupported` until the release that supports the value. The settings are
/// an input of the request and never part of the context.
///
/// ```
/// use kalyx::command::Settings;
///
/// assert_eq!(Settings::new(), Settings::default());
/// ```
///
/// No other value can be built:
///
/// ```compile_fail,E0639
/// let settings = kalyx::command::Settings {};
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Settings {}

impl Settings {
    /// The default settings, the current semantics.
    #[must_use]
    pub const fn new() -> Self {
        Self {}
    }
}

/// A request to the command entry.
///
/// Start from [`Request::new`], which sets the operation, the variable and
/// the input, and change the versions and the settings with the `with_`
/// methods. The versions are numbers that the caller chooses and that the
/// outcome echoes, so that the caller can tell which input, context and
/// settings a result belongs to. [`Request::with_operand`] appends an entry
/// to the operand table, for an operation whose signature reads roles of the
/// table, such as `divrem`, `fexpr` or `mpoly`; [`OperationMeta::roles`]
/// gives the roles of each operation.
///
/// ```
/// use kalyx::Request;
/// use kalyx::command::Settings;
///
/// let request = Request::new("diff", "t", "t^3")
///     .with_input_version(4)
///     .with_context_version(2)
///     .with_settings(Settings::new())
///     .with_settings_version(1);
/// assert_eq!(request.operation, "diff");
/// assert_eq!((request.input_version, request.context_version), (4, 2));
/// assert!(request.operands.is_empty());
/// ```
///
/// Code outside the library builds a request only with [`Request::new`]:
///
/// ```compile_fail,E0639
/// let request = kalyx::Request {
///     operation: String::from("eval"),
///     variable: String::new(),
///     input: String::from("1"),
///     operands: Vec::new(),
///     input_version: 0,
///     context_version: 0,
///     settings: kalyx::command::Settings::new(),
///     settings_version: 0,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Request {
    /// The name of the operation, such as `eval`, `expand` or `divrem`;
    /// [`operations`] lists every operation with its name.
    pub operation: String,
    /// The variable, a symbol name, for an operation that reads one, such as
    /// `expand`, `f-diff` or `ineq`; an operation that reads none, such as
    /// `eval` or `mpoly`, ignores it. [`OperationMeta::reads_variable`] tells
    /// which operations read it, and `session-set` reads it when the operation
    /// that it runs does.
    pub variable: String,
    /// The input text, the operand of index 0: a text in the input syntax of
    /// `docs/semantics.md`; for `precision` and `ball`, a number of bits; for
    /// `assume`, also `-`, which stands for no facts; or, in a session, the
    /// name of a binding, for an operation that takes its stored value as a
    /// whole (`series-coeff` takes only such a name).
    pub input: String,
    /// The operand table: the operands after the input, in their order, so
    /// that the entry `operands[k-1]` is the operand of index `k`. Empty for
    /// a request of [`Request::new`].
    pub operands: Vec<Operand>,
    /// The version of the input, such as the revision of the text of a
    /// cell; echoed by the outcome.
    pub input_version: u64,
    /// The version of the computation context that the input refers to, such
    /// as a document or a session; echoed by the outcome. [`execute`] does not
    /// check it, and [`Session::execute`](crate::session::Session::execute)
    /// requires the version of its session.
    pub context_version: u64,
    /// The settings of the request.
    pub settings: Settings,
    /// The version of the settings, such as the revision of the settings of
    /// a document; echoed by the outcome.
    pub settings_version: u64,
}

impl Request {
    /// The request for `operation` on `input`, in the variable `variable`,
    /// with an empty operand table, the versions 0 and the default settings.
    #[must_use]
    pub fn new(operation: &str, variable: &str, input: &str) -> Self {
        Self {
            operation: String::from(operation),
            variable: String::from(variable),
            input: String::from(input),
            operands: Vec::new(),
            input_version: 0,
            context_version: 0,
            settings: Settings::new(),
            settings_version: 0,
        }
    }

    /// This request with the entry of the role `role` and the text `text`
    /// appended to its operand table.
    ///
    /// ```
    /// use kalyx::Request;
    /// use kalyx::command::Operand;
    ///
    /// let request = Request::new("eval", "x", "1").with_operand("scope", "x: real");
    /// assert_eq!(request.operands, [Operand::new("scope", "x: real")]);
    /// ```
    #[must_use]
    pub fn with_operand(mut self, role: &str, text: &str) -> Self {
        self.operands.push(Operand::new(role, text));
        self
    }

    /// This request with the input version `version`.
    #[must_use]
    pub fn with_input_version(mut self, version: u64) -> Self {
        self.input_version = version;
        self
    }

    /// This request with the context version `version`.
    #[must_use]
    pub fn with_context_version(mut self, version: u64) -> Self {
        self.context_version = version;
        self
    }

    /// This request with the settings `settings`.
    #[must_use]
    pub fn with_settings(mut self, settings: Settings) -> Self {
        self.settings = settings;
        self
    }

    /// This request with the settings version `version`.
    #[must_use]
    pub fn with_settings_version(mut self, version: u64) -> Self {
        self.settings_version = version;
        self
    }
}

/// An entry of the operand table of a [`Request`]: the role of an operand
/// and its text.
///
/// The signature of an operation, which its component contract states,
/// names the roles that it reads, whether each is required, optional or
/// repeatable, and how the text of each is read, as
/// [`RoleMeta::start_symbol`] gives it.
/// Operations whose signatures read no table roles (`eval`, `expand`, `diff`,
/// `discriminant`, `squarefree`, `roots`, `simplify`, `factor`, `apart`,
/// `rat-diff`, `alg`, `minpoly`, `complex`, `complex-roots`, `conjugate`,
/// `norm2`, `complex-minpoly`, `complex-real`, `complex-imag`, `ineq`,
/// `interval`, `set`, `set-complement`, `rel-not`, `session-vars`, `col-len`,
/// `literal`, `iter-repeat`, `iter-list`, `iter-collect`, `iter-step`,
/// `encode-value`, `decode-value`, `value-digest`, `program`, `fn`, and `call`)
/// reject every entry as an unknown role.
///
/// ```
/// use kalyx::command::Operand;
///
/// let operand = Operand::new("scope", "x: positive");
/// assert_eq!((operand.role.as_str(), operand.text.as_str()), ("scope", "x: positive"));
/// ```
///
/// Code outside the library builds an entry only with [`Operand::new`]:
///
/// ```compile_fail,E0639
/// let operand = kalyx::command::Operand {
///     role: String::from("scope"),
///     text: String::from("x: real"),
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Operand {
    /// The role of the operand, a name of the signature of the operation.
    pub role: String,
    /// The text of the operand, read as [`RoleMeta::start_symbol`] of its role
    /// says.
    pub text: String,
}

impl Operand {
    /// The entry of the role `role` with the text `text`.
    #[must_use]
    pub fn new(role: &str, text: &str) -> Self {
        Self {
            role: String::from(role),
            text: String::from(text),
        }
    }
}

/// The quotient and remainder returned by `divrem`.
///
/// Both parts are canonical terms in the variable of the request. Like
/// [`Term`](crate::term::Term) and
/// [`SquarefreeDecomposition`](crate::algebra::SquarefreeDecomposition), this
/// type does not implement `PartialEq` or `Eq` so callers compare terms through
/// a charged [`Context`].
#[derive(Clone, Debug)]
pub struct DivremAnswer {
    quotient: Term,
    remainder: Term,
}

impl DivremAnswer {
    /// The result with these parts, which the caller checked: canonical terms
    /// that are numbers or expanded polynomials in one variable.
    pub(crate) const fn from_parts(quotient: Term, remainder: Term) -> Self {
        Self {
            quotient,
            remainder,
        }
    }

    /// Whether `self` and `other` hold equal parts, charged as
    /// [`Term::equals`](crate::term::Term::equals).
    pub(crate) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        Ok(self.quotient.equals(&other.quotient, context)?
            && self.remainder.equals(&other.remainder, context)?)
    }

    /// The quotient of the polynomial division.
    #[must_use]
    pub const fn quotient(&self) -> &Term {
        &self.quotient
    }

    /// The remainder of the polynomial division.
    #[must_use]
    pub const fn remainder(&self) -> &Term {
        &self.remainder
    }

    /// Formats the result as a single printable ASCII line
    /// `"quotient: <q>; remainder: <r>"`, charging every byte to `context` via
    /// [`Context::charge_output`] before constructing the output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, and `Cancelled` or `DeadlineExceeded`
    /// on request interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        const PREFIX: &str = "quotient: ";
        const MIDDLE: &str = "; remainder: ";
        context.charge_output(PREFIX.len() as u64)?;
        let quotient = self.quotient.display(context)?;
        context.charge_output(MIDDLE.len() as u64)?;
        let remainder = self.remainder.display(context)?;
        let mut out =
            String::with_capacity(PREFIX.len() + quotient.len() + MIDDLE.len() + remainder.len());
        out.push_str(PREFIX);
        out.push_str(&quotient);
        out.push_str(MIDDLE);
        out.push_str(&remainder);
        Ok(out)
    }
}

impl StorageCost for DivremAnswer {
    /// The costs of the quotient and the remainder.
    fn storage(&self) -> Storage {
        self.quotient
            .storage()
            .saturating_add(self.remainder.storage())
    }
}

/// The Bézout cofactors and greatest common divisor returned by `gcdex`.
///
/// The three terms satisfy `left * input + right * other = gcd`, with `gcd`
/// monic (or `0` when both inputs are `0`) and cofactors of lowest degree.
#[derive(Clone, Debug)]
pub struct GcdexAnswer {
    left: Term,
    right: Term,
    gcd: Term,
}

impl GcdexAnswer {
    /// The result with these parts, which the caller checked: canonical terms
    /// that are numbers or expanded polynomials in one variable, with a gcd
    /// that is monic or 0.
    pub(crate) const fn from_parts(left: Term, right: Term, gcd: Term) -> Self {
        Self { left, right, gcd }
    }

    /// Whether `self` and `other` hold equal parts, charged as
    /// [`Term::equals`](crate::term::Term::equals).
    pub(crate) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        Ok(self.left.equals(&other.left, context)?
            && self.right.equals(&other.right, context)?
            && self.gcd.equals(&other.gcd, context)?)
    }

    /// The Bézout cofactor multiplying the left (`input`) polynomial.
    #[must_use]
    pub const fn left(&self) -> &Term {
        &self.left
    }

    /// The Bézout cofactor multiplying the `right` polynomial.
    #[must_use]
    pub const fn right(&self) -> &Term {
        &self.right
    }

    /// The monic greatest common divisor (or `0` when both inputs are `0`).
    #[must_use]
    pub const fn gcd(&self) -> &Term {
        &self.gcd
    }

    /// Formats the result as a single printable ASCII line
    /// `"left: <s>; right: <t>; gcd: <g>"`, charging every byte to `context`
    /// via [`Context::charge_output`] before constructing the output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, and `Cancelled` or `DeadlineExceeded`
    /// on request interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        const LEFT: &str = "left: ";
        const RIGHT: &str = "; right: ";
        const GCD: &str = "; gcd: ";
        context.charge_output(LEFT.len() as u64)?;
        let left = self.left.display(context)?;
        context.charge_output(RIGHT.len() as u64)?;
        let right = self.right.display(context)?;
        context.charge_output(GCD.len() as u64)?;
        let gcd = self.gcd.display(context)?;
        let mut out = String::with_capacity(
            LEFT.len() + left.len() + RIGHT.len() + right.len() + GCD.len() + gcd.len(),
        );
        out.push_str(LEFT);
        out.push_str(&left);
        out.push_str(RIGHT);
        out.push_str(&right);
        out.push_str(GCD);
        out.push_str(&gcd);
        Ok(out)
    }
}

impl StorageCost for GcdexAnswer {
    /// The costs of the two cofactors and the gcd.
    fn storage(&self) -> Storage {
        self.left
            .storage()
            .saturating_add(self.right.storage())
            .saturating_add(self.gcd.storage())
    }
}

/// The structured answer of an assumption query (`ask` or `f-ask`), pairing a
/// three-valued [`Truth`] with its [`Evidence`] level, an optional domain
/// condition [`Term`] (`None` for `ask`, `Some(condition)` for `f-ask`), and
/// the explicit [`Assumptions`] scope under which the query was answered.
///
/// The answer is about the points where the input has a value. That of `f-ask`
/// says in its condition which these are; that of `ask` does not say it.
///
/// All fields are private so the invariant `evidence.truth() == truth` holds
/// for every constructed value. Like [`Term`](crate::term::Term) and
/// [`DivremAnswer`], this type does not implement `PartialEq` or `Eq` so an
/// optional condition term is compared through a charged [`Context`].
///
/// ```
/// use kalyx::command::Answer;
/// use kalyx::context::CancelFlag;
/// use kalyx::{Context, Evidence, Limits, Request, Settled, Truth, execute};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let request = Request::new("ask", "", "x")
///     .with_operand("property", "positive")
///     .with_operand("scope", "x: positive");
/// let outcome = execute(&request, &mut context);
/// let Settled::Value(Answer::Query(answer)) = outcome.result().as_ref().unwrap() else {
///     panic!("expected Answer::Query");
/// };
/// assert_eq!(answer.truth(), Truth::True);
/// assert_eq!(answer.evidence(), Evidence::Proved);
/// assert!(answer.condition().is_none());
/// assert_eq!(answer.format_display(&mut context)?, "true; evidence: proved");
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// Its fields are private, so code outside the library cannot construct one
/// with a struct literal:
///
/// ```compile_fail,E0451
/// use kalyx::assumptions::Assumptions;
/// use kalyx::command::QueryAnswer;
/// use kalyx::{Evidence, Truth};
///
/// let _ = QueryAnswer {
///     truth: Truth::True,
///     evidence: Evidence::Proved,
///     condition: None,
///     scope: Assumptions::new(),
/// };
/// ```
#[derive(Clone, Debug)]
pub struct QueryAnswer {
    truth: Truth,
    evidence: Evidence,
    condition: Option<Term>,
    scope: Assumptions,
}

impl QueryAnswer {
    /// Builds a validated [`QueryAnswer`], rejecting any `(truth, evidence)`
    /// pair that violates `evidence.truth() == truth` with `Fault(Internal)`.
    pub(crate) fn new(
        truth: Truth,
        evidence: Evidence,
        condition: Option<Term>,
        scope: Assumptions,
    ) -> Result<Self> {
        if evidence.truth() != truth {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "query answer truth does not agree with its evidence",
            ));
        }
        Ok(Self {
            truth,
            evidence,
            condition,
            scope,
        })
    }

    /// Whether `self` and `other` hold equal parts: one unit for the truth
    /// value and the evidence and one per entry of the scope, and the comparison
    /// of the conditions.
    pub(crate) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge((self.scope.len() as u64).saturating_add(1))?;
        if (self.truth, self.evidence) != (other.truth, other.evidence) || self.scope != other.scope
        {
            return Ok(false);
        }
        match (&self.condition, &other.condition) {
            (Some(left), Some(right)) => left.equals(right, context),
            (None, None) => Ok(true),
            (Some(_), None) | (None, Some(_)) => Ok(false),
        }
    }

    /// The three-valued truth value decided by the query.
    #[must_use]
    pub const fn truth(&self) -> Truth {
        self.truth
    }

    /// The evidence level backing [`truth`](Self::truth).
    #[must_use]
    pub const fn evidence(&self) -> Evidence {
        self.evidence
    }

    /// The domain condition of the queried expression (`None` for `ask`,
    /// `Some(condition)` for `f-ask`): that of its function value, joined with
    /// `b != 0` for the base `b` of every negative power that the term still
    /// writes, by branch in a `piecewise`, unless the former covers the power
    /// already, as below an `and` or in a `substitute`.
    #[must_use]
    pub const fn condition(&self) -> Option<&Term> {
        match &self.condition {
            Some(term) => Some(term),
            None => None,
        }
    }

    /// The explicit assumption scope under which the query was answered.
    #[must_use]
    pub const fn scope(&self) -> &Assumptions {
        &self.scope
    }

    /// Formats the query answer as a single printable ASCII line
    /// `"<truth>; evidence: <evidence>"`, where `<truth>` is `"true"`,
    /// `"false"`, or `"unknown"` and `<evidence>` is `"proved"`, `"refuted"`,
    /// `"numeric-evidence"`, or `"unknown"`.
    ///
    /// Charges the exact output byte length via [`Context::charge_output`]
    /// before allocating or returning any string, so a limit failure or
    /// cancellation produces no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes` or `max_work` is
    /// exceeded, and `Cancelled` or `DeadlineExceeded` on request
    /// interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        const SEPARATOR: &str = "; evidence: ";
        let truth = truth_keyword(self.truth);
        let evidence = evidence_keyword(self.evidence);
        let len = (truth.len() as u64)
            .saturating_add(SEPARATOR.len() as u64)
            .saturating_add(evidence.len() as u64);
        context.charge_output(len)?;
        let mut out = String::with_capacity(truth.len() + SEPARATOR.len() + evidence.len());
        out.push_str(truth);
        out.push_str(SEPARATOR);
        out.push_str(evidence);
        Ok(out)
    }
}

impl StorageCost for QueryAnswer {
    /// One node and one byte for the truth value and the evidence, and the
    /// costs of the condition, when there is one, and of the scope.
    fn storage(&self) -> Storage {
        let own = Storage::new(1, 1).saturating_add(self.scope.storage());
        match &self.condition {
            Some(condition) => own.saturating_add(condition.storage()),
            None => own,
        }
    }
}

/// The lowercase ASCII keyword of `truth`.
pub(super) const fn truth_keyword(truth: Truth) -> &'static str {
    match truth {
        Truth::True => "true",
        Truth::False => "false",
        Truth::Unknown => "unknown",
    }
}

/// The lowercase ASCII keyword of `evidence`.
pub(crate) const fn evidence_keyword(evidence: Evidence) -> &'static str {
    match evidence {
        Evidence::Proved => "proved",
        Evidence::Refuted => "refuted",
        Evidence::NumericEvidence => "numeric-evidence",
        Evidence::Unknown => "unknown",
    }
}

/// The lowercase ASCII keyword of `guarantee`.
pub(crate) const fn guarantee_keyword(guarantee: Guarantee) -> &'static str {
    match guarantee {
        Guarantee::Exact => "exact",
        Guarantee::Certified => "certified",
        Guarantee::Estimated => "estimated",
        Guarantee::Heuristic => "heuristic",
    }
}

/// A multivariate polynomial over $\mathbb{Q}$ paired with its parent
/// [`MultivariateRing`], returned by `mpoly`, `mgcd`, `msubs`, and `mdiff`.
///
/// Both fields are private so the polynomial always belongs to its stored
/// ring. Like [`MultivariatePolynomial`] and [`DivremAnswer`], this type
/// omits `PartialEq`, `Eq`, `Ord`, and `Hash` so arbitrarily large
/// polynomials are never compared without charging a [`Context`].
///
/// ```
/// use kalyx::command::Answer;
/// use kalyx::context::CancelFlag;
/// use kalyx::{Context, Limits, Request, Settled, execute};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let request = Request::new("mpoly", "", "(x + y)^2")
///     .with_operand("variables", "x, y")
///     .with_operand("monomial_order", "lex");
/// let outcome = execute(&request, &mut context);
/// let Settled::Value(Answer::MultivariatePolynomial(answer)) = outcome.result().as_ref().unwrap()
/// else {
///     panic!("expected Answer::MultivariatePolynomial");
/// };
/// assert_eq!(answer.ring().variables(), ["x", "y"]);
/// assert_eq!(answer.polynomial().total_degree(), Some(2));
/// assert_eq!(answer.format_display(&mut context)?, "x^2 + 2*x*y + y^2");
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// Its fields are private, so code outside the library cannot construct one
/// with a struct literal:
///
/// ```compile_fail,E0451
/// use kalyx::coefficient::Rationals;
/// use kalyx::command::MultivariatePolynomialAnswer;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut context).unwrap();
/// let polynomial = ring.zero(&mut context).unwrap();
/// let _ = MultivariatePolynomialAnswer { ring, polynomial };
/// ```
///
/// It does not implement `PartialEq`; callers compare polynomials through
/// their ring rather than with `==`:
///
/// ```compile_fail,E0369
/// use kalyx::command::MultivariatePolynomialAnswer;
///
/// fn same(left: &MultivariatePolynomialAnswer, right: &MultivariatePolynomialAnswer) -> bool {
///     left == right
/// }
/// ```
#[derive(Clone, Debug)]
pub struct MultivariatePolynomialAnswer {
    ring: MultivariateRing<Rationals>,
    polynomial: MultivariatePolynomial<Rationals>,
}

impl MultivariatePolynomialAnswer {
    /// Builds a [`MultivariatePolynomialAnswer`] pairing `ring` and
    /// `polynomial`.
    pub(super) const fn new(
        ring: MultivariateRing<Rationals>,
        polynomial: MultivariatePolynomial<Rationals>,
    ) -> Self {
        Self { ring, polynomial }
    }

    /// The parent multivariate polynomial ring $\mathbb{Q}[x_1, \dots, x_n]$.
    #[must_use]
    pub const fn ring(&self) -> &MultivariateRing<Rationals> {
        &self.ring
    }

    /// The canonical multivariate polynomial in [`ring`](Self::ring).
    #[must_use]
    pub const fn polynomial(&self) -> &MultivariatePolynomial<Rationals> {
        &self.polynomial
    }

    /// Formats the polynomial as a single printable ASCII line in strictly
    /// descending monomial order under [`ring().order()`](MultivariateRing::order),
    /// charging every emitted byte to `context` via [`Context::charge_output`]
    /// before writing.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, and `Cancelled` or `DeadlineExceeded`
    /// on request interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        crate::algebra::format_multivariate_polynomial(&self.ring, &self.polynomial, context)
    }
}

/// A real rational-endpoint enclosure paired with its [`Guarantee`], requested
/// and working bit precisions, and producing [`NumericMethod`], returned by
/// `ball` (arity 3) and numerical evaluation commands.
///
/// All fields are private so metadata invariants hold on every constructed
/// value. This type omits `PartialEq`, `Eq`, `Ord`, and `Hash` because
/// outward-rounded enclosures have no unique canonical equality.
///
/// ```compile_fail,E0451
/// use kalyx::command::RealBallAnswer;
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Rational;
/// use kalyx::numerical::{NumericMethod, RealBall};
/// use kalyx::{Context, Guarantee, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ball = RealBall::from_rational(&Rational::from(1_i64), 16, &mut context).unwrap();
/// let _ = RealBallAnswer {
///     ball,
///     guarantee: Guarantee::Certified,
///     bits: 16,
///     working_bits: 16,
///     method: NumericMethod::Ball,
/// };
/// ```
///
/// ```compile_fail,E0369
/// use kalyx::command::RealBallAnswer;
///
/// fn same(left: &RealBallAnswer, right: &RealBallAnswer) -> bool {
///     left == right
/// }
/// ```
#[derive(Clone, Debug)]
pub struct RealBallAnswer {
    ball: RealBall,
    guarantee: Guarantee,
    bits: u32,
    working_bits: u32,
    method: NumericMethod,
}

impl RealBallAnswer {
    /// Whether `self` and `other` hold the same enclosure and metadata, for one
    /// unit and one more per endpoint.
    pub(crate) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        Ok(self.ball.same_fields(&other.ball, context)?
            && self.guarantee == other.guarantee
            && self.bits == other.bits
            && self.working_bits == other.working_bits
            && self.method == other.method)
    }

    /// Builds a [`RealBallAnswer`] from a validated enclosure and metadata.
    pub(crate) const fn new(
        ball: RealBall,
        guarantee: Guarantee,
        bits: u32,
        working_bits: u32,
        method: NumericMethod,
    ) -> Self {
        Self {
            ball,
            guarantee,
            bits,
            working_bits,
            method,
        }
    }

    /// The rational-endpoint real enclosure.
    #[must_use]
    pub const fn ball(&self) -> &RealBall {
        &self.ball
    }

    /// The guarantee level of the enclosure.
    #[must_use]
    pub const fn guarantee(&self) -> Guarantee {
        self.guarantee
    }

    /// The requested output precision in bits.
    #[must_use]
    pub const fn bits(&self) -> u32 {
        self.bits
    }

    /// The working precision in bits used to produce this enclosure.
    #[must_use]
    pub const fn working_bits(&self) -> u32 {
        self.working_bits
    }

    /// The numerical method echoed by the producer.
    #[must_use]
    pub const fn method(&self) -> NumericMethod {
        self.method
    }

    /// Formats field 6 of a `real-ball` answer line:
    /// `"[<lo>, <hi>]; guarantee: <g>; bits: <b>; working_bits: <w>; method: <m>"`,
    /// charging every emitted byte to `context` via [`Context::charge_output`].
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, and `Cancelled` or `DeadlineExceeded`
    /// on request interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        numerical::format_real_ball_text(self, context)
    }

    /// Formats field 9 of a `real-ball` answer line as the display-only
    /// pure-integer midpoint-plus-radius decimal approximation
    /// `"<mid> +/- <rad>"`, charging integer work to `max_work` and output
    /// bytes via [`Context::charge_output`].
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes` or `max_work` is
    /// exceeded, and `Cancelled` or `DeadlineExceeded` on request
    /// interruption, returning no partial output.
    pub fn format_decimal_approx(&self, context: &mut Context) -> Result<String> {
        numerical::format_real_ball_decimal(self, context)
    }
}

impl StorageCost for RealBallAnswer {
    /// One node and one byte for the metadata, whose fields have a fixed width,
    /// and the cost of the ball.
    fn storage(&self) -> Storage {
        Storage::new(1, 1).saturating_add(self.ball.storage())
    }
}

/// A complex rectangular rational-endpoint enclosure paired with its
/// [`Guarantee`], requested and working bit precisions, and producing
/// [`NumericMethod`], returned by `ball` (arity 5) and numerical evaluation
/// commands.
///
/// All fields are private so metadata invariants hold on every constructed
/// value. This type omits `PartialEq`, `Eq`, `Ord`, and `Hash`.
///
/// ```compile_fail,E0451
/// use kalyx::command::ComplexBallAnswer;
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Rational;
/// use kalyx::numerical::{ComplexBall, NumericMethod};
/// use kalyx::{Context, Guarantee, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ball = ComplexBall::from_rational(&Rational::from(1_i64), 16, &mut context).unwrap();
/// let _ = ComplexBallAnswer {
///     ball,
///     guarantee: Guarantee::Certified,
///     bits: 16,
///     working_bits: 16,
///     method: NumericMethod::Ball,
/// };
/// ```
///
/// ```compile_fail,E0369
/// use kalyx::command::ComplexBallAnswer;
///
/// fn same(left: &ComplexBallAnswer, right: &ComplexBallAnswer) -> bool {
///     left == right
/// }
/// ```
#[derive(Clone, Debug)]
pub struct ComplexBallAnswer {
    ball: ComplexBall,
    guarantee: Guarantee,
    bits: u32,
    working_bits: u32,
    method: NumericMethod,
}

impl ComplexBallAnswer {
    /// Whether `self` and `other` hold the same enclosure and metadata, for one
    /// unit and one more per endpoint.
    pub(crate) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        Ok(self.ball.same_fields(&other.ball, context)?
            && self.guarantee == other.guarantee
            && self.bits == other.bits
            && self.working_bits == other.working_bits
            && self.method == other.method)
    }

    /// Builds a [`ComplexBallAnswer`] from a validated enclosure and metadata.
    pub(crate) const fn new(
        ball: ComplexBall,
        guarantee: Guarantee,
        bits: u32,
        working_bits: u32,
        method: NumericMethod,
    ) -> Self {
        Self {
            ball,
            guarantee,
            bits,
            working_bits,
            method,
        }
    }

    /// The rational-endpoint complex rectangular enclosure.
    #[must_use]
    pub const fn ball(&self) -> &ComplexBall {
        &self.ball
    }

    /// The guarantee level of the enclosure.
    #[must_use]
    pub const fn guarantee(&self) -> Guarantee {
        self.guarantee
    }

    /// The requested output precision in bits.
    #[must_use]
    pub const fn bits(&self) -> u32 {
        self.bits
    }

    /// The working precision in bits used to produce this enclosure.
    #[must_use]
    pub const fn working_bits(&self) -> u32 {
        self.working_bits
    }

    /// The numerical method echoed by the producer.
    #[must_use]
    pub const fn method(&self) -> NumericMethod {
        self.method
    }

    /// Formats field 6 of a `complex-ball` answer line:
    /// `"([<rlo>, <rhi>], [<ilo>, <ihi>]); guarantee: <g>; bits: <b>; working_bits: <w>; method: <m>"`,
    /// charging every emitted byte to `context` via [`Context::charge_output`].
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, and `Cancelled` or `DeadlineExceeded`
    /// on request interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        numerical::format_complex_ball_text(self, context)
    }

    /// Formats field 9 of a `complex-ball` answer line as the display-only
    /// pure-integer midpoint-plus-radius decimal approximation
    /// `"(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)"` unconditionally,
    /// charging integer work to `max_work` and output bytes via
    /// [`Context::charge_output`].
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes` or `max_work` is
    /// exceeded, and `Cancelled` or `DeadlineExceeded` on request
    /// interruption, returning no partial output.
    pub fn format_decimal_approx(&self, context: &mut Context) -> Result<String> {
        numerical::format_complex_ball_decimal(self, context)
    }
}

impl StorageCost for ComplexBallAnswer {
    /// One node and one byte for the metadata, whose fields have a fixed width,
    /// and the cost of the ball.
    fn storage(&self) -> Storage {
        Storage::new(1, 1).saturating_add(self.ball.storage())
    }
}

/// The value of a result, one variant for each kind of value that an
/// operation returns.
///
/// Each variant is a value kind of the table of value kinds in
/// `docs/semantics.md`. A term is written as a value line; the other kinds are
/// written as answer lines. Code that reads an answer matches its variants
/// with a wildcard arm, since later releases add variants. `decode-value` gives
/// a variant of any kind that an encoding can have.
///
/// ```
/// use kalyx::command::Answer;
/// use kalyx::context::CancelFlag;
/// use kalyx::{Context, Limits, Request, Settled, execute};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let outcome = execute(&Request::new("diff", "x", "x^2"), &mut context);
/// let text = match outcome.result() {
///     Ok(Settled::Value(Answer::Term(term))) => term.display(&mut context)?,
///     // Later releases add kinds of values and states.
///     Ok(_) => String::from("another value or a state"),
///     Err(error) => String::from(error.message()),
/// };
/// assert_eq!(text, "2*x");
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum Answer {
    /// A term of the term core.
    Term(Term),
    /// A quotient and remainder from univariate polynomial division (`divrem`).
    Divrem(DivremAnswer),
    /// Bézout cofactors and greatest common divisor (`gcdex`).
    Gcdex(GcdexAnswer),
    /// A Yun square-free decomposition (`squarefree`).
    Squarefree(SquarefreeDecomposition),
    /// Isolated real roots of a univariate polynomial over $\mathbb{Q}$ (`roots`, `refine`).
    Roots(RealRoots),
    /// Distinct and multiplicity-weighted real root counts (`count-roots`).
    RootCount(RootCount),
    /// A function value pairing a canonical term, domain condition, and
    /// explicit assumption scope (`fexpr`, `f-refine`, `f-diff`, `f-subs`,
    /// `series-coeff`).
    FunctionValue(FunctionValue),
    /// Complete factorization of a univariate polynomial over $\mathbb{Q}$ (`factor`).
    Factorization(Factorization),
    /// Partial fraction decomposition of a univariate rational function over
    /// $\mathbb{Q}$ (`apart`).
    PartialFractions(PartialFractions),
    /// A reduced univariate rational function over $\mathbb{Q}$ with preserved
    /// denominator conditions (`rat-diff`).
    RationalFunction(RationalFunction),
    /// A query result pairing a [`Truth`] and [`Evidence`] with an optional
    /// domain condition and explicit assumption scope (`ask`, `f-ask`,
    /// `complex-equal`, `contains`).
    Query(QueryAnswer),
    /// A multivariate polynomial ring $\mathbb{Q}[x_1, \dots, x_n]$ (`poly-ring`).
    MultivariateRing(MultivariateRing<Rationals>),
    /// A multivariate polynomial over $\mathbb{Q}$ paired with its parent ring
    /// (`mpoly`, `mgcd`, `msubs`, `mdiff`).
    MultivariatePolynomial(MultivariatePolynomialAnswer),
    /// Ordered multivariate polynomial division with remainder (`mdiv`).
    MultivariateDivision(MultivariateDivision),
    /// Complete multivariate polynomial factorization over $\mathbb{Q}$ (`mfactor`).
    MultivariateFactorization(MultivariateFactorization),
    /// A truncated Taylor or Laurent series expansion (`f-series`).
    Series(SeriesExpansion),
    /// A canonical real algebraic number (`alg`, `alg-root`, `radical`,
    /// `alg-at`, `norm2`, `complex-real`, `complex-imag`).
    RealAlgebraic(RealAlgebraic),
    /// A canonical complex algebraic number (`complex`, `complex-root`,
    /// `conjugate`, `principal-root`, `complex-at`, `field-value`).
    ComplexAlgebraic(ComplexAlgebraic),
    /// Isolated complex roots of a univariate polynomial over $\mathbb{Q}$
    /// (`complex-roots`).
    ComplexRoots(ComplexRoots),
    /// A canonical real interval set (`interval`, `set`, `set-union`,
    /// `set-intersect`, `set-difference`, `set-complement`).
    RealSet(RealSet),
    /// A solved univariate real inequality or boolean relation (`ineq`,
    /// `rel-and`, `rel-or`, `rel-not`).
    RealRelation(RealRelation),
    /// An embedded algebraic number field (`number-field`).
    NumberField(NumberField),
    /// A reduced number-field element paired with its embedded parent field
    /// (`field-element`).
    FieldElement(FieldElement),
    /// A numerical precision configuration (`precision`).
    Precision(Precision),
    /// A certified real rational-endpoint enclosure with guarantee and method
    /// metadata (`ball`, `approx`).
    RealBall(RealBallAnswer),
    /// A certified complex rational-endpoint enclosure with guarantee and
    /// method metadata (`ball`, `approx`).
    ComplexBall(ComplexBallAnswer),
    /// A dyadically rounded rational with exact rounding relation (`round`).
    RoundedReal(RoundedReal),
    /// A value of the kind `list`, whose elements [`Value::as_list`] gives
    /// (`session-vars`, `col-elem`, `col-slice`, `col-concat`, `col-field`,
    /// `col-lookup`, `literal`, `iter-collect`, `deps`).
    List(Value),
    /// An assumption scope: what is assumed of each symbol (`assume`,
    /// `assumptions`).
    AssumptionScope(Assumptions),
    /// A three-valued truth value (`col-equal`, `col-contains`, `literal`).
    Truth(Truth),
    /// A value of the kind `text`, whose string [`Value::as_text`] gives
    /// (`col-elem`, `col-slice`, `col-concat`, `col-field`, `col-lookup`,
    /// `literal`, `encode-value`, `value-digest`).
    Text(Value),
    /// A value of the kind `tuple`, whose elements [`Value::as_tuple`] gives
    /// (`col-elem`, `col-slice`, `col-concat`, `col-field`, `col-lookup`,
    /// `literal`).
    Tuple(Value),
    /// A value of the kind `record`, whose entries [`Value::as_record`] gives
    /// (`col-elem`, `col-field`, `col-lookup`, `literal`, `iter-step`, `rand-int`,
    /// `rand-permute`).
    Record(Value),
    /// A value of the kind `map`, whose entries [`Value::as_map`] gives
    /// (`col-elem`, `col-field`, `col-lookup`, `literal`).
    Map(Value),
    /// A value of the kind `iterator`, whose state [`Value::as_iterator`] gives
    /// (`iter-range`, `iter-counter`, `iter-repeat`, `iter-list`, `iter-map`,
    /// `iter-filter`, `iter-zip`, `iter-product`, `iter-permutations`,
    /// `iter-combinations`, `col-elem`, `col-field`, `col-lookup`, `literal`).
    Iterator(Value),
    /// A value of the kind `user-function`, a function with the values that it
    /// has captured, which [`Value::as_user_function`] gives (`fn`, `program`,
    /// `call`, `decode-value`, `col-elem`, `col-field`, `col-lookup`, `literal`).
    UserFunction(Value),
    /// A value of the kind `program`, whose compiled form
    /// [`Value::as_program`] gives (`decode-value`, `program`, `call`, `col-elem`,
    /// `col-field`, `col-lookup`, `literal`).
    Program(Value),
    /// The evidence of a decision on its own (`decode-value`, `col-elem`,
    /// `col-field`, `col-lookup`, `literal`).
    Evidence(Evidence),
    /// A finite binary64 number (`decode-value`, `col-elem`, `col-field`,
    /// `col-lookup`, `literal`).
    Binary64Value(Binary64Value),
    /// The state of a reproducible random stream (`rand-stream`, `rand-fork`,
    /// `decode-value`, `col-elem`, `col-field`, `col-lookup`, `literal`).
    RandomStream(RandomStream),
    /// A univariate polynomial with its ring (`decode-value`, `col-elem`,
    /// `col-field`, `col-lookup`, `literal`).
    Polynomial(ErasedPolynomial),
}

impl Answer {
    /// The value that this answer holds: what a session stores for it, and what
    /// [`encode_value`](crate::encoding::encode_value) takes.
    ///
    /// The value has the kind of the variant. A term, a collection and an
    /// iterator share their storage with the answer, and a truth value is
    /// one code; any other payload is copied, for one work unit per node and
    /// byte of its cost. A variant whose payload is a [`Value`] gives that
    /// value as it is, whatever its kind.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::encoding::encode_value;
    /// use kalyx::{Context, Limits, Request, Settled, execute};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let outcome = execute(&Request::new("roots", "x", "x^2 - 2"), &mut context);
    /// let Ok(Settled::Value(answer)) = outcome.result() else {
    ///     panic!("the request gives a value");
    /// };
    /// let value = answer.to_value(&mut context)?;
    /// assert_eq!(value.kind_name(), "roots");
    /// assert_eq!(encode_value(&value, &mut context)?[..2], [0x01, 0x04]);
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the value does not fit the storage limits or its
    /// charge does not fit the work, both before anything is copied; and
    /// `Cancelled` or `DeadlineExceeded` on interruption.
    pub fn to_value(&self, context: &mut Context) -> Result<Value> {
        values::value_of(self, context)
    }
}

/// The outcome of a request: the versions of the request and its result.
///
/// The result is a [`Settled`] answer, a value or a mathematical state, or
/// the [`Error`] that ended the request, as every method with states returns
/// it. Operations that may abandon a bounded verification method (`factor`
/// and `apart`) can return [`Settled::State`] with
/// [`MathState::NotApplicable`](crate::MathState::NotApplicable). `approx`
/// returns the state `NotConverged`, `Undecided`, `IterationLimit` or
/// `NotApplicable` when its evaluation does not converge. `program`, `call`,
/// `iter-collect` and `iter-step` return the state in which a condition, a command
/// or a function ends that they run, `session-set` that of the operation that it
/// runs, and in a session every operation that of a call of a user function in one of
/// its operands. Only [`execute`] and
/// [`Session::execute`](crate::session::Session::execute) build an outcome,
/// and [`serialize`] writes it as a line.
#[derive(Clone, Debug)]
#[must_use = "an outcome holds the result or the error of its request"]
pub struct Outcome {
    input_version: u64,
    context_version: u64,
    settings_version: u64,
    committed_context_version: Option<u64>,
    result: Result<Settled<Answer>>,
}

impl Outcome {
    /// The outcome of `request`: its result with the version of the session that
    /// it committed, if it did.
    pub(crate) fn of(request: &Request, result: Result<(Settled<Answer>, Option<u64>)>) -> Self {
        let (result, committed_context_version) = match result {
            Ok((settled, committed)) => (Ok(settled), committed),
            Err(error) => (Err(error), None),
        };
        Self {
            input_version: request.input_version,
            context_version: request.context_version,
            settings_version: request.settings_version,
            committed_context_version,
            result,
        }
    }

    /// The input version of the request.
    #[must_use]
    pub const fn input_version(&self) -> u64 {
        self.input_version
    }

    /// The context version of the request.
    #[must_use]
    pub const fn context_version(&self) -> u64 {
        self.context_version
    }

    /// The settings version of the request.
    #[must_use]
    pub const fn settings_version(&self) -> u64 {
        self.settings_version
    }

    /// The version of the session after the commit of this request, one more
    /// than its [context version](Outcome::context_version), or `None` when
    /// the request committed nothing: every request of the stateless
    /// [`execute`], and in a session every request that only reads, fails or
    /// ends in a state.
    #[must_use]
    pub const fn committed_context_version(&self) -> Option<u64> {
        self.committed_context_version
    }

    /// The result: an answer or a state, or the error that ended the
    /// request.
    #[must_use]
    pub const fn result(&self) -> &Result<Settled<Answer>> {
        &self.result
    }

    /// The result, consuming the outcome.
    pub fn into_result(self) -> Result<Settled<Answer>> {
        self.result
    }
}

/// Runs `request` under `context` and returns its outcome, which echoes the
/// versions of the request.
///
/// The entry checks the settings, then finds the operation in the dispatch
/// table; then it checks each entry of the operand table, which charges one
/// unit before it looks up the role in the signature of the operation, and
/// each required role of the signature, and only then runs the operation:
/// `eval` parses the input, `expand` and `diff` check the variable, then
/// parse the input and work on the polynomial of the term. The first failure
/// ends the request. Every step of the work is charged to `context`, which
/// the caller creates with the limits, the deadline and the cancellation
/// probe of the request; the entry never creates a context and never charges
/// output. An error of an operand carries the entry frame of the operation
/// and the index of the operand as its first [cause frame](Error::frames).
///
/// A host that runs the requests of a job one after another creates a
/// context for each, on one clock of the job and with the deadline of the
/// job, and checks the cancellation flag and the deadline of the job between
/// two of them, since a request that fails before its first charge point
/// reports its own error and not the cancellation. It publishes a line for
/// every request that ran: the line under the context of the request, or,
/// when that fails and the outcome is an error, of any kind, the line under a
/// fresh context, with a fresh flag and no deadline; a value or a state is
/// never written again. The job stops at a cancellation or a passed
/// deadline, goes on after a fault or a `ResourceLimit`, and ends in one
/// terminal state, as the contract of the command entry states for a job of
/// several requests:
///
/// ```
/// use kalyx::command::serialize;
/// use kalyx::context::{CancelFlag, Clock, MonotonicClock};
/// use kalyx::{Context, ErrorKind, Limits, Outcome, Request, execute};
///
/// /// The terminal states of a job.
/// #[derive(Debug, PartialEq, Eq)]
/// enum JobState {
///     Completed,
///     Failed,
///     Cancelled,
///     ResourceExhausted,
/// }
///
/// /// The line that the job publishes for `outcome`, if any, and the errors
/// /// of its request: the error of the outcome, and the error of `serialize`
/// /// when the line fails under `context`, the context of the request.
/// fn publish(outcome: &Outcome, context: &mut Context) -> (Option<Vec<u8>>, Vec<ErrorKind>) {
///     let mut errors = Vec::new();
///     if let Err(error) = outcome.result() {
///         errors.push(error.kind());
///     }
///     let line = match serialize(outcome, context) {
///         Ok(line) => Some(line),
///         Err(error) => {
///             errors.push(error.kind());
///             match outcome.result() {
///                 // The fallback step, for an error of any kind: a fresh
///                 // flag and no deadline.
///                 Err(_) => {
///                     let mut fresh = Context::new(Limits::new(), CancelFlag::new());
///                     serialize(outcome, &mut fresh).ok()
///                 }
///                 // A value or a state is never written again.
///                 Ok(_) => None,
///             }
///         }
///     };
///     (line, errors)
/// }
///
/// /// Runs `requests` one after another on `clock`, the clock of the job,
/// /// until `deadline`, a reading of that clock, or until `flag` is set, and
/// /// returns the lines that the job publishes and its terminal state.
/// fn run_job(
///     requests: &[Request],
///     mut clock: MonotonicClock,
///     deadline: u64,
///     flag: &CancelFlag,
/// ) -> (Vec<Vec<u8>>, JobState) {
///     let mut lines = Vec::new();
///     let mut failed = false;
///     for request in requests {
///         // Between two requests, the host checks cancellation, then the
///         // deadline of the job, itself.
///         if flag.is_cancelled() {
///             return (lines, JobState::Cancelled);
///         }
///         if clock.now() >= deadline {
///             return (lines, JobState::ResourceExhausted);
///         }
///         // One context per request: its budget, a copy of the clock of the
///         // job, which keeps its origin, the deadline of the job and the
///         // flag of the job.
///         let mut context =
///             Context::with_observers(Limits::new(), Box::new(clock), Box::new(flag.clone()))
///                 .with_deadline(deadline);
///         let outcome = execute(request, &mut context);
///         let (line, errors) = publish(&outcome, &mut context);
///         lines.extend(line);
///         let cancelled = errors.contains(&ErrorKind::Cancelled);
///         if cancelled || errors.contains(&ErrorKind::DeadlineExceeded) {
///             // The job stops; once its cancellation is requested, it ends
///             // cancelled, whatever stopped it.
///             let state = if cancelled || flag.is_cancelled() {
///                 JobState::Cancelled
///             } else {
///                 JobState::ResourceExhausted
///             };
///             return (lines, state);
///         }
///         // A fault or a `ResourceLimit` fails the job and does not stop it.
///         failed |= !errors.is_empty();
///     }
///     let state = if failed { JobState::Failed } else { JobState::Completed };
///     (lines, state)
/// }
///
/// let mut clock = MonotonicClock::new();
/// // The deadline of the job, a minute after its start, on the clock of the job.
/// let deadline = clock.now().saturating_add(60_000_000_000);
/// let requests = [
///     Request::new("eval", "x", "1/3 + 1/6"),
///     Request::new("eval", "x", "1/0").with_input_version(2),
///     Request::new("diff", "x", "x^2").with_input_version(3),
/// ];
/// let flag = CancelFlag::new();
/// // The division by zero fails the job, and the next request still runs.
/// let (lines, state) = run_job(&requests, clock, deadline, &flag);
/// assert_eq!(state, JobState::Failed);
/// assert_eq!(lines.len(), 3);
/// assert_eq!(lines[0], b"value\t0\t0\t0\t1/2\n");
/// assert!(lines[1].starts_with(b"error\t2\t0\t0\tDivisionByZero\t"));
/// assert_eq!(lines[2], b"value\t3\t0\t0\t2*x\n");
/// let (lines, state) = run_job(&requests[2..], clock, deadline, &flag);
/// assert_eq!((lines.len(), state), (1, JobState::Completed));
/// // A deadline of the job that has passed stops it before its next request.
/// let (lines, state) = run_job(&requests, clock, 0, &flag);
/// assert_eq!((lines.len(), state), (0, JobState::ResourceExhausted));
/// // So does a cancellation.
/// flag.cancel();
/// let (lines, state) = run_job(&requests, clock, deadline, &flag);
/// assert_eq!((lines.len(), state), (0, JobState::Cancelled));
/// ```
///
/// # Errors
///
/// The outcome holds the error that ended the request:
///
/// - `Fault(Unsupported)`, without a span and without a frame, for settings
///   other than the default, for an unknown operation and for an operation
///   that needs a session;
/// - `Fault(Unsupported)`, without a span, for an entry of the operand table
///   whose role the operation does not read, with the frame of the operation
///   at the index of the entry;
/// - for an operation that
///   [reads the variable](OperationMeta::reads_variable), without a span and
///   without a frame: `Fault(Syntax)` for a variable that is not a symbol
///   name, `Fault(Unsupported)` for a reserved name, and, in `mdiff`,
///   `Fault(UnknownSymbol)` for a variable that is not in its ring;
/// - for an operation whose signature reads roles of the operand table:
///   `Fault(Syntax)`, without a span, for the second entry of a role that is
///   not repeatable, with the frame of the operation at the index of that
///   entry; `Fault(Syntax)`, without a span and without a frame, for a
///   required role that the table does not hold; and `ResourceLimit` naming
///   `max_input_bytes`, without a span and without a frame, when the table is
///   not empty and the bytes of the input and of every entry exceed that
///   limit;
/// - the errors of `parse`, each with a span into the operand that failed:
///   among them `Fault(Syntax)` with the empty span at the end of the operand
///   when it is missing, and `Fault(NonIntegerExponent)`;
/// - the errors of building a function value from the text of an operand, each
///   with a span into that operand: that of the syntax node that was being
///   built, such as `Fault(OutsideDomain)` for `log(0)` in `fexpr`; that of the
///   exponent with its parentheses for an exponent that is not an integer or
///   exceeds `max_exponent`; or that of the whole expression for the steps
///   after the last node;
/// - `Fault(UnknownSymbol)`, without a span, for an operand that is read with
///   `literal_input`, is one symbol without a binding and does not take every
///   value, with the frame of the operation at the index of that operand;
/// - `Fault(UnknownSymbol)` when the input of `eval` holds a free symbol, and
///   the errors of expansion, the algebraic algorithm (such as
///   `Fault(DivisionByZero)` for a zero divisor in `divrem`), and conversion
///   back to a term or structured answer, all without a span;
/// - the request failures of the charges.
///
/// The errors of `parse` have the frame of the operation at the index of the
/// operand that failed. An error of the operation itself has it at the index
/// of an operand when it arises while the entry prepares that operand, such as
/// in the expansion of the `right` of `gcd` or in the check that the `point`
/// of `at` is a rational number. The others have it at the index 0, the input,
/// also when the value of another operand is at fault, as for a zero `divisor`
/// of `divrem` or a `width` of `refine` that is not positive. A set of optional
/// roles that `precision` or `ball` does not allow fails with
/// `Fault(Syntax)`, without a span and without a frame. The request failures
/// of a charge have the frame of the step that charged, if that step has one.
pub fn execute(request: &Request, context: &mut Context) -> Outcome {
    Outcome::of(request, result_of(request, context))
}

/// The result of `request` outside a session, which commits nothing: steps 1
/// and 2 of its order, then the steps of the operation. An operation that
/// needs a session fails at step 2, before any charge.
fn result_of(request: &Request, context: &mut Context) -> Result<(Settled<Answer>, Option<u64>)> {
    let Found { name, operation } = find(request)?;
    if dispatch::requires_session(operation) {
        return Err(dispatch::session_required());
    }
    let settled = dispatch::run(name, operation, request, context)?;
    Ok((settled, None))
}

/// The operation of a request, as the dispatch table holds it.
#[derive(Clone, Copy)]
pub(crate) struct Found {
    name: &'static str,
    operation: dispatch::CommandOperation,
}

impl Found {
    /// Whether the operation is `session-clear`, the one operation that
    /// removes bindings.
    pub(crate) const fn is_clear(self) -> bool {
        matches!(self.operation, dispatch::CommandOperation::SessionClear)
    }
}

/// Steps 1 and 2 of the order of `request`: checks its settings, then finds
/// its operation in the dispatch table; charges nothing.
pub(crate) fn find(request: &Request) -> Result<Found> {
    check_default(&request.settings)?;
    let (name, operation) = dispatch::lookup(&request.operation)?;
    Ok(Found { name, operation })
}

/// Checks that `settings` is the default, the only settings that this
/// release supports; charges nothing. The check compares the whole record
/// with its default, so a setting that a later release adds is checked
/// without a change here.
fn check_default<S: Default + PartialEq>(settings: &S) -> Result<()> {
    if *settings == S::default() {
        Ok(())
    } else {
        Err(Error::new(
            FaultKind::Unsupported,
            None,
            "settings other than the default are not supported in this release",
        ))
    }
}
