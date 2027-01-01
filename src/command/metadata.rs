//! The read-only metadata of the dispatch table: the operations with the
//! operands that each reads, for the help of the command-line program, for
//! its check of missing operands and for other hosts of the library.
//!
//! The names and the roles come from the dispatch table and the signatures
//! that the command entry itself runs by, and the match of [`describe`] has
//! no wildcard, so an operation cannot join the table without its metadata.
//! The table is built at compile time: reading it allocates nothing.

use super::dispatch::{self, CommandOperation, OPERATIONS, signature};

/// How often a role may appear in the operand table of a request.
///
/// A `match` needs a wildcard arm, since a later release may add a presence:
///
/// ```
/// use kalyx::command::RolePresence;
///
/// fn is_required(presence: RolePresence) -> bool {
///     match presence {
///         RolePresence::Required | RolePresence::RequiredRepeatable => true,
///         _ => false,
///     }
/// }
/// assert!(is_required(RolePresence::RequiredRepeatable));
/// ```
///
/// ```compile_fail,E0004
/// use kalyx::command::RolePresence;
///
/// fn is_required(presence: RolePresence) -> bool {
///     match presence {
///         RolePresence::Required | RolePresence::RequiredRepeatable => true,
///         RolePresence::Optional | RolePresence::Repeatable => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum RolePresence {
    /// Exactly once.
    Required,
    /// At most once; the operation applies the default that its signature
    /// states when the table does not hold the role.
    Optional,
    /// Any number of times (zero or more), in the order of the table.
    Repeatable,
    /// One or more times, in the order of the table.
    RequiredRepeatable,
}

/// A role of the operand table that an operation reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoleMeta {
    /// The name of the role, a name of the library of the form
    /// `[a-z][a-z0-9_]*`.
    pub(super) name: &'static str,
    /// How often the role may appear.
    pub(super) presence: RolePresence,
    /// How the text of the role is read.
    start_symbol: &'static str,
}

impl RoleMeta {
    /// The role `name` with its presence and its start symbol.
    pub(super) const fn new(
        name: &'static str,
        presence: RolePresence,
        start_symbol: &'static str,
    ) -> Self {
        Self {
            name,
            presence,
            start_symbol,
        }
    }

    /// The name of the role, as [`Operand::role`](super::Operand::role)
    /// gives it.
    #[must_use]
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// How often the role may appear in the operand table of a request.
    #[must_use]
    pub fn presence(&self) -> RolePresence {
        self.presence
    }

    /// How the text of the role is read: a start symbol of the grammar in
    /// `docs/semantics.md`, such as `input`, `literal_input` or `scope_input`,
    /// or, for a text that is not read by the grammar, one of these names:
    ///
    /// - `property`: the keyword of a
    ///   [`Property`](crate::assumptions::Property), such as `positive`;
    /// - `symbols`: distinct symbol names separated by commas, or none;
    /// - `monomial_order`: `lex`, `grlex` or `grevlex`;
    /// - `binding`: `NAME = VALUE`, where `VALUE` is an expression or, for
    ///   `approx`, also a ball literal;
    /// - `u32` and `usize`: the decimal digits of a number of that type;
    /// - `rounding`: `nearest`, `down`, `up`, `zero` or `away`;
    /// - `precision`: a number of bits, or the display text of a
    ///   [`Precision`](crate::numerical::Precision);
    /// - `random_algorithm`: the keyword of a
    ///   [`RandomAlgorithm`](crate::random::RandomAlgorithm), which is `chacha20`;
    /// - `symbol`: one symbol name, without white space;
    /// - `operation`: the name of an operation that `session-set` runs: one that
    ///   needs no session, or one that commits nothing and has no role `name` or
    ///   `operation`, such as `assumptions`;
    /// - `assume_mode`: `merge` or `replace`;
    /// - `identifier`: one identifier `[A-Za-z_][A-Za-z0-9_]*`, with or without
    ///   ASCII whitespace around it, including reserved names and keywords,
    ///   never looked up as a session binding;
    /// - `deps_kind`: `expr`, `fn`, `program` or `call`, with or without ASCII
    ///   whitespace around it.
    ///
    /// The role `scope` of `approx` and of `assumptions` is read with
    /// `scope_input` and takes `-` for the empty scope as well. In a session, the
    /// names in an expression, a condition or a `literal_input` stand for their
    /// stored values, and the name of a stored value of the right kind can stand
    /// for a whole text that is read with `condition_input`, `field_input`,
    /// `literal_input`, `precision`, `scope_input` or `set_input`.
    #[must_use]
    pub fn start_symbol(&self) -> &'static str {
        self.start_symbol
    }
}

/// An operation of the dispatch table, with what it reads of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperationMeta {
    name: &'static str,
    reads: Reads,
    roles: &'static [RoleMeta],
    summary: &'static str,
    since: &'static str,
    requires_session: bool,
}

impl OperationMeta {
    /// The metadata of an entry of the dispatch table.
    const fn of((name, operation): (&'static str, CommandOperation)) -> Self {
        let (reads, since, summary) = describe(operation);
        Self {
            name,
            reads,
            roles: signature(operation).roles,
            summary,
            since,
            requires_session: dispatch::requires_session(operation),
        }
    }

    /// The name of the operation, as [`Request::operation`](super::Request)
    /// gives it.
    #[must_use]
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// Whether the operation reads the variable of the request.
    #[must_use]
    pub fn reads_variable(&self) -> bool {
        matches!(self.reads, Reads::VariableAndInput)
    }

    /// Whether the operation reads the input of the request.
    #[must_use]
    pub fn reads_input(&self) -> bool {
        !matches!(self.reads, Reads::RolesOnly)
    }

    /// The roles of the operand table that the operation reads, in the
    /// order of its signature. The table of a `session-set` request also holds
    /// the roles of the operation that its role `operation` names.
    #[must_use]
    pub fn roles(&self) -> &'static [RoleMeta] {
        self.roles
    }

    /// Whether the operation runs in a session only, through
    /// [`Session::execute`](crate::session::Session::execute); the stateless
    /// [`execute`](super::execute) fails with `Unsupported` for it.
    #[must_use]
    pub fn requires_session(&self) -> bool {
        self.requires_session
    }

    /// One line on what the operation computes, without a period at its end.
    #[must_use]
    pub fn summary(&self) -> &'static str {
        self.summary
    }

    /// The version that first had the operation, such as `v0.1.0`.
    #[must_use]
    pub fn since(&self) -> &'static str {
        self.since
    }
}

/// The metadata of every entry of the dispatch table, in its order.
static METADATA: [OperationMeta; OPERATIONS.len()] = {
    let mut table = [OperationMeta::of(OPERATIONS[0]); OPERATIONS.len()];
    let mut index = 1;
    while index < table.len() {
        table[index] = OperationMeta::of(OPERATIONS[index]);
        index += 1;
    }
    table
};

/// The operations that a request may name, in the order of the dispatch
/// table.
///
/// ```
/// use kalyx::command::operations;
///
/// let first = &operations()[0];
/// assert_eq!((first.name(), first.since()), ("eval", "v0.1.0"));
/// ```
#[must_use]
pub fn operations() -> &'static [OperationMeta] {
    &METADATA
}

/// The operation named `name`, compared byte for byte; `None` when the
/// dispatch table does not hold the name.
///
/// ```
/// use kalyx::command::{RolePresence, operation};
///
/// let divrem = operation("divrem").ok_or("no such operation")?;
/// assert!(divrem.reads_variable() && divrem.reads_input());
/// let divisor = &divrem.roles()[0];
/// assert_eq!(divisor.name(), "divisor");
/// assert_eq!(divisor.presence(), RolePresence::Required);
/// assert_eq!(divisor.start_symbol(), "input");
/// assert!(operation("Divrem").is_none());
/// # Ok::<(), &str>(())
/// ```
#[must_use]
pub fn operation(name: &str) -> Option<&'static OperationMeta> {
    METADATA.iter().find(|operation| operation.name == name)
}

/// What an operation reads of a request beside its operand table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reads {
    /// The input; the variable is ignored.
    Input,
    /// The variable and the input.
    VariableAndInput,
    /// Neither: the variable and the input are ignored.
    RolesOnly,
}

/// The first release.
const V0_1: &str = "v0.1.0";

/// The second release.
const V0_2: &str = "v0.2.0";

/// The third release.
const V0_3: &str = "v0.3.0";

/// Whether `operation` reads the variable of the request.
pub(super) const fn reads_variable(operation: CommandOperation) -> bool {
    matches!(describe(operation).0, Reads::VariableAndInput)
}

/// What `operation` reads beside its roles, the version that first had it
/// and its summary.
const fn describe(operation: CommandOperation) -> (Reads, &'static str, &'static str) {
    use CommandOperation as Op;
    use Reads::{Input, RolesOnly, VariableAndInput};
    match operation {
        Op::Eval => (
            Input,
            V0_1,
            "canonical value of an expression without free symbols",
        ),
        Op::Expand => (
            VariableAndInput,
            V0_1,
            "expansion of a polynomial in the variable",
        ),
        Op::Diff => (
            VariableAndInput,
            V0_1,
            "derivative of a polynomial by the variable",
        ),
        Op::Divrem => (
            VariableAndInput,
            V0_2,
            "quotient and remainder of two polynomials",
        ),
        Op::Gcd => (
            VariableAndInput,
            V0_2,
            "monic greatest common divisor of two polynomials",
        ),
        Op::Gcdex => (
            VariableAndInput,
            V0_2,
            "greatest common divisor of two polynomials with its cofactors",
        ),
        Op::Resultant => (VariableAndInput, V0_2, "resultant of two polynomials"),
        Op::Discriminant => (VariableAndInput, V0_2, "discriminant of a polynomial"),
        Op::Compose => (VariableAndInput, V0_2, "composition of two polynomials"),
        Op::Squarefree => (
            VariableAndInput,
            V0_2,
            "square-free decomposition of a polynomial",
        ),
        Op::Roots => (
            VariableAndInput,
            V0_2,
            "isolating intervals of the real roots of a polynomial",
        ),
        Op::CountRoots => (
            VariableAndInput,
            V0_2,
            "number of real roots of a polynomial, all or between two bounds",
        ),
        Op::Refine => (
            VariableAndInput,
            V0_2,
            "real roots of a polynomial in intervals of at most a given width",
        ),
        Op::Fexpr => (Input, V0_2, "function expression with its domain condition"),
        Op::Simplify => (Input, V0_2, "canonical form of an expression"),
        Op::Factor => (
            VariableAndInput,
            V0_2,
            "factorization of a polynomial over the rationals",
        ),
        Op::Apart => (
            VariableAndInput,
            V0_2,
            "partial fractions of a rational function",
        ),
        Op::FRefine => (
            Input,
            V0_2,
            "function expression rewritten by the facts of a scope",
        ),
        Op::Ask => (
            Input,
            V0_2,
            "whether an expression has a property under a scope",
        ),
        Op::FAsk => (
            Input,
            V0_2,
            "whether a function expression has a property under a scope",
        ),
        Op::PolyRing => (RolesOnly, V0_2, "polynomial ring in several variables"),
        Op::Mpoly => (
            Input,
            V0_2,
            "expansion of a polynomial in several variables",
        ),
        Op::Mdiv => (
            Input,
            V0_2,
            "division of a polynomial in several variables by a list of divisors",
        ),
        Op::Mgcd => (
            Input,
            V0_2,
            "monic greatest common divisor in several variables",
        ),
        Op::Mfactor => (
            Input,
            V0_2,
            "factorization in several variables over the rationals",
        ),
        Op::MpAt => (
            Input,
            V0_2,
            "value of a polynomial in several variables at a rational point",
        ),
        Op::Msubs => (
            Input,
            V0_2,
            "simultaneous substitution into a polynomial in several variables",
        ),
        Op::Mdiff => (
            VariableAndInput,
            V0_2,
            "partial derivative of a polynomial by the variable",
        ),
        Op::FDiff => (
            VariableAndInput,
            V0_2,
            "derivative of a function expression, of any order",
        ),
        Op::RatDiff => (VariableAndInput, V0_2, "derivative of a rational function"),
        Op::FSeries => (
            VariableAndInput,
            V0_2,
            "Taylor or Laurent series of a function expression about a center",
        ),
        Op::Alg => (Input, V0_2, "value of a real algebraic expression"),
        Op::AlgRoot => (
            VariableAndInput,
            V0_2,
            "real root of a polynomial by its index, counted from 0",
        ),
        Op::Radical => (
            Input,
            V0_2,
            "real root of a real algebraic number, of a given degree",
        ),
        Op::AlgCompare => (
            Input,
            V0_2,
            "order of two real algebraic numbers, as -1, 0 or 1",
        ),
        Op::Minpoly => (
            VariableAndInput,
            V0_2,
            "minimal polynomial of a real algebraic number",
        ),
        Op::AlgAt => (
            VariableAndInput,
            V0_2,
            "value of a rational function at a real algebraic point",
        ),
        Op::FSubs => (
            Input,
            V0_2,
            "simultaneous substitution into a function expression",
        ),
        Op::Subs => (Input, V0_2, "simultaneous substitution into an expression"),
        Op::At => (
            VariableAndInput,
            V0_2,
            "value of a rational function at a rational point",
        ),
        Op::Complex => (Input, V0_2, "value of a complex algebraic expression"),
        Op::ComplexRoots => (
            VariableAndInput,
            V0_2,
            "complex roots of a polynomial with their multiplicities",
        ),
        Op::ComplexRoot => (
            VariableAndInput,
            V0_2,
            "complex root of a polynomial by its index, counted from 0",
        ),
        Op::Conjugate => (
            Input,
            V0_2,
            "complex conjugate of a complex algebraic number",
        ),
        Op::Norm2 => (Input, V0_2, "squared modulus of a complex algebraic number"),
        Op::PrincipalRoot => (
            Input,
            V0_2,
            "principal root of a complex algebraic number, of a given degree",
        ),
        Op::ComplexMinpoly => (
            VariableAndInput,
            V0_2,
            "minimal polynomial of a complex algebraic number",
        ),
        Op::ComplexAt => (
            VariableAndInput,
            V0_2,
            "value of a rational function at a complex algebraic point",
        ),
        Op::ComplexEqual => (
            Input,
            V0_2,
            "whether two complex algebraic numbers are equal",
        ),
        Op::ComplexReal => (Input, V0_2, "real part of a complex algebraic number"),
        Op::ComplexImag => (Input, V0_2, "imaginary part of a complex algebraic number"),
        Op::Ineq => (
            VariableAndInput,
            V0_2,
            "real solutions of an inequality or a condition",
        ),
        Op::Interval => (Input, V0_2, "canonical form of one real interval"),
        Op::Set => (Input, V0_2, "canonical form of a real set"),
        Op::SetUnion => (Input, V0_2, "union of two real sets"),
        Op::SetIntersect => (Input, V0_2, "intersection of two real sets"),
        Op::SetDifference => (Input, V0_2, "difference of two real sets"),
        Op::SetComplement => (Input, V0_2, "complement of a real set in the real line"),
        Op::Contains => (
            Input,
            V0_2,
            "whether a real set contains a real algebraic number",
        ),
        Op::RelAnd => (
            VariableAndInput,
            V0_2,
            "real solutions of two conditions together",
        ),
        Op::RelOr => (
            VariableAndInput,
            V0_2,
            "real solutions of either of two conditions",
        ),
        Op::RelNot => (
            VariableAndInput,
            V0_2,
            "real solutions of the negation of a condition",
        ),
        Op::NumberField => (
            VariableAndInput,
            V0_2,
            "number field of an irreducible polynomial and one of its roots",
        ),
        Op::FieldElement => (Input, V0_2, "element of a number field, reduced"),
        Op::FieldValue => (Input, V0_2, "complex value of an element of a number field"),
        Op::Precision => (
            Input,
            V0_3,
            "numerical precision, with its rounding and tolerances",
        ),
        Op::Ball => (
            Input,
            V0_3,
            "certified enclosure of the numbers between given bounds",
        ),
        Op::Round => (
            Input,
            V0_3,
            "rational number rounded to a number of binary digits",
        ),
        Op::Approx => (
            Input,
            V0_3,
            "certified numerical enclosure of a function expression",
        ),
        Op::SessionSet => (
            VariableAndInput,
            V0_3,
            "value of another operation, bound to a name of the session",
        ),
        Op::SessionGet => (RolesOnly, V0_3, "value bound to a name of the session"),
        Op::SessionVars => (RolesOnly, V0_3, "names that the session binds"),
        Op::SessionClear => (
            RolesOnly,
            V0_3,
            "number of bindings removed from the session, one or all",
        ),
        Op::Assume => (
            Input,
            V0_3,
            "assumptions of the session, with facts added or replaced",
        ),
        Op::Assumptions => (
            RolesOnly,
            V0_3,
            "assumptions of the session, or given scopes merged",
        ),
        Op::SeriesCoeff => (
            Input,
            V0_3,
            "coefficient of one power in a series that the session binds",
        ),
        Op::ColLen => (
            Input,
            V0_3,
            "number of characters, elements or entries of a collection",
        ),
        Op::ColElem => (
            Input,
            V0_3,
            "element of a string, list or tuple at a zero-based position",
        ),
        Op::ColSlice => (Input, V0_3, "half-open slice of a string, list or tuple"),
        Op::ColConcat => (
            Input,
            V0_3,
            "concatenation of two strings, two lists or two tuples",
        ),
        Op::ColEqual => (
            Input,
            V0_3,
            "three-valued structural equality of two values",
        ),
        Op::ColField => (Input, V0_3, "value of a named field of a record"),
        Op::ColLookup => (Input, V0_3, "value of a key in a map"),
        Op::ColContains => (Input, V0_3, "whether a map has an entry for a key"),
        Op::Literal => (
            Input,
            V0_3,
            "value of a literal, collection, string, truth or expression",
        ),
        Op::EncodeValue => (Input, V0_3, "canonical encoding of a value, in hexadecimal"),
        Op::DecodeValue => (Input, V0_3, "value of an encoding written in hexadecimal"),
        Op::ValueDigest => (
            Input,
            V0_3,
            "SHA-256 digest of the encoding of a value, in hexadecimal",
        ),
        Op::Program => (Input, V0_3, "result of a program"),
        Op::Fn => (
            Input,
            V0_3,
            "user function, bound to its name in the session",
        ),
        Op::Call => (
            Input,
            V0_3,
            "result of a call of a user function that the session binds",
        ),
        Op::RandStream => (Input, V0_3, "random stream of an integer seed"),
        Op::RandFork => (Input, V0_3, "child of a random stream for a label"),
        Op::RandInt => (
            Input,
            V0_3,
            "uniform random integers between two bounds, with the stream after them",
        ),
        Op::RandPermute => (
            Input,
            V0_3,
            "random permutation of a list, with the stream after it",
        ),
        Op::Deps => (
            Input,
            V0_3,
            "direct session binding names read by a compiled unit",
        ),
        Op::IterRange => (
            Input,
            V0_3,
            "lazy sequence of integers in a half-open range",
        ),
        Op::IterCounter => (
            Input,
            V0_3,
            "unbounded lazy sequence of integers from a start and step",
        ),
        Op::IterRepeat => (Input, V0_3, "unbounded lazy sequence repeating one value"),
        Op::IterList => (Input, V0_3, "lazy sequence of the elements of a list"),
        Op::IterMap => (
            Input,
            V0_3,
            "lazy sequence of the results of a user function",
        ),
        Op::IterFilter => (
            Input,
            V0_3,
            "lazy sequence of the elements that a user function accepts",
        ),
        Op::IterZip => (Input, V0_3, "lazy sequence of pairs from two iterators"),
        Op::IterProduct => (
            RolesOnly,
            V0_3,
            "lazy Cartesian product of zero or more lists",
        ),
        Op::IterPermutations => (
            Input,
            V0_3,
            "lazy sequence of ordered choices of positions from a list",
        ),
        Op::IterCombinations => (
            Input,
            V0_3,
            "lazy sequence of increasing choices of positions from a list",
        ),
        Op::IterCollect => (Input, V0_3, "list of all elements of a finite iterator"),
        Op::IterStep => (
            Input,
            V0_3,
            "one step of an iterator, as a record with next, status and optional value",
        ),
    }
}
