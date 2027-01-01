//! The dispatch table of the command entry and its operations.
//!
//! The table is the one place that registers the operations by name: a
//! request names its operation, the table gives the operation of that name,
//! and a `match` runs it. A name that the table does not hold is an unknown
//! operation, whose message lists the operations of the table.
//! Each operation has a signature, the roles of the operand table that it
//! reads.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::algebra;
use crate::assumptions::{Assumptions, Property};
use crate::coefficient::{NumberField, Rationals, require_same_parent};
use crate::functions::substitute_term;
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::{
    self, ComplexAlgebraic, ComplexRoots, FieldElement, RealAlgebraic, RealRoots,
};
use crate::real_sets::{self, RealRelation, RealSet};
use crate::term::Term;
use crate::value::Value;
use crate::{
    CauseFrame, Context, Error, ErrorKind, Evidence, FaultKind, LimitField, Result, Settled, Span,
    Truth,
};

use super::bindings::{parse_function_binding, parse_term_binding};
use super::metadata::{RoleMeta, RolePresence, reads_variable};
use super::operands::stored::{self, RoleTerms};
use super::operands::{self, Binds, Entry, FunctionText, Reading, Signature, Stop, Table, settled};
use super::values::{answer_of, copied};
use super::{Answer, DivremAnswer, GcdexAnswer, QueryAnswer, Request};

/// An operation of the command entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CommandOperation {
    /// `eval`: the canonical term of a closed input.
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
    /// `roots`: exact real root isolation over $\mathbb{Q}[x]$.
    Roots,
    /// `count-roots`: closed-interval real root counting over $\mathbb{Q}[x]$.
    CountRoots,
    /// `refine`: isolating interval refinement over $\mathbb{Q}[x]$.
    Refine,
    /// `fexpr`: function value $(t, C, S)$ from input and optional `scope`.
    Fexpr,
    /// `simplify`: term-core canonicalization without witness removal.
    Simplify,
    /// `factor`: complete univariate polynomial factorization over $\mathbb{Q}[x]$.
    Factor,
    /// `apart`: partial fraction decomposition of a univariate rational function over $\mathbb{Q}$.
    Apart,
    /// `f-refine`: scoped local normalization of a function value $(t, C, S)$.
    FRefine,
    /// `ask`: assumption query against a canonical term with required `property` and optional `scope`.
    Ask,
    /// `f-ask`: assumption query against a function value with the condition of its whole domain.
    FAsk,
    /// `poly-ring`: multivariate polynomial ring $\mathbb{Q}[x_1, \dots, x_n]$ with monomial order.
    PolyRing,
    /// `mpoly`: expand input into a multivariate polynomial over $\mathbb{Q}$.
    Mpoly,
    /// `mdiv`: ordered multivariate polynomial division with remainder.
    Mdiv,
    /// `mgcd`: monic multimodular multivariate greatest common divisor.
    Mgcd,
    /// `mfactor`: complete multivariate polynomial factorization over $\mathbb{Q}$.
    Mfactor,
    /// `mp-at`: evaluate a multivariate polynomial at rational points.
    MpAt,
    /// `msubs`: simultaneous polynomial substitution in a multivariate ring.
    Msubs,
    /// `mdiff`: partial derivative of a multivariate polynomial by `variable`.
    Mdiff,
    /// `f-diff`: symbolic differentiation of a function value $(t, C, S)$ by `variable`.
    FDiff,
    /// `rat-diff`: exact derivative of a univariate rational function over $\mathbb{Q}$ by `variable`.
    RatDiff,
    /// `f-series`: truncated Taylor or Laurent series expansion of a function value $(t, C, S)$ in `variable`.
    FSeries,
    /// `alg`: exact evaluation of a closed real algebraic expression.
    Alg,
    /// `alg-root`: select the 0-based ascending distinct real root `index` of a polynomial in `variable`.
    AlgRoot,
    /// `radical`: real-branch `degree`-th root of a closed real algebraic expression.
    Radical,
    /// `alg-compare`: exact comparison of two closed real algebraic expressions (`-1`, `0`, `1`).
    AlgCompare,
    /// `minpoly`: monic irreducible minimal polynomial of a closed real algebraic expression in `variable`.
    Minpoly,
    /// `alg-at`: exact evaluation of a univariate rational function in `variable` at a real algebraic `point`.
    AlgAt,
    /// `f-subs`: simultaneous substitution into a function value $(t, C, S)$ with assumption-to-condition conversion.
    FSubs,
    /// `subs`: simultaneous single-pass substitution into a canonical term.
    Subs,
    /// `at`: domain-first rational-function evaluation in `variable` at a rational `point`.
    At,
    /// `complex`: exact evaluation of a closed complex algebraic expression.
    Complex,
    /// `complex-roots`: exact complex root isolation over $\mathbb{Q}[x]$.
    ComplexRoots,
    /// `complex-root`: select the 0-based `(Re, Im)` ascending distinct complex root `index`.
    ComplexRoot,
    /// `conjugate`: complex conjugate of a closed complex algebraic expression.
    Conjugate,
    /// `norm2`: squared modulus of a closed complex algebraic expression.
    Norm2,
    /// `principal-root`: principal `degree`-th root (`Arg in (-pi, pi]`) of a complex algebraic expression.
    PrincipalRoot,
    /// `complex-minpoly`: monic irreducible minimal polynomial of a complex algebraic expression in `variable`.
    ComplexMinpoly,
    /// `complex-at`: exact evaluation of a univariate rational function in `variable` at a complex algebraic `point`.
    ComplexAt,
    /// `complex-equal`: exact structural equality of two complex algebraic expressions with `Evidence`.
    ComplexEqual,
    /// `complex-real`: real-part projection of a closed complex algebraic expression.
    ComplexReal,
    /// `complex-imag`: imaginary-part projection of a closed complex algebraic expression.
    ComplexImag,
    /// `ineq`: solve a univariate real inequality or boolean condition in `variable`.
    Ineq,
    /// `interval`: read a single real interval in `set_input` syntax as a canonical `RealSet`.
    Interval,
    /// `set`: read a real set in `set_input` syntax as a canonical `RealSet`.
    Set,
    /// `set-union`: canonical union of two real sets (`input` and `right`).
    SetUnion,
    /// `set-intersect`: canonical intersection of two real sets (`input` and `right`).
    SetIntersect,
    /// `set-difference`: canonical set difference of two real sets (`input` minus `right`).
    SetDifference,
    /// `set-complement`: canonical complement of a real set in $\mathbb{R}$.
    SetComplement,
    /// `contains`: exact membership test of a closed real algebraic `point` in a real set.
    Contains,
    /// `rel-and`: conjunction of two univariate real relations (`input` and `right`) in `variable`.
    RelAnd,
    /// `rel-or`: disjunction of two univariate real relations (`input` and `right`) in `variable`.
    RelOr,
    /// `rel-not`: domain-preserving negation of a univariate real relation in `variable`.
    RelNot,
    /// `number-field`: embedded number field from an irreducible polynomial in `variable` and complex algebraic `embedding`.
    NumberField,
    /// `field-element`: reduced number-field element in generator `a` over `field`.
    FieldElement,
    /// `field-value`: complex algebraic evaluation of a field element in `field`.
    FieldValue,
    /// `precision`: numerical precision, rounding, tolerance, guard-bit and iteration configuration.
    Precision,
    /// `ball`: certified real (arity 3) or complex (arity 5) rational-endpoint enclosure.
    Ball,
    /// `round`: exact dyadic rounding of a closed rational with comparison relation.
    Round,
    /// `approx`: certified numerical enclosure evaluation of an expression with explicit precision, scope, and bindings.
    Approx,
    /// `session-set`: the value of another operation bound to a name of the session.
    SessionSet,
    /// `session-get`: the value bound to a name of the session.
    SessionGet,
    /// `session-vars`: the names that the session binds.
    SessionVars,
    /// `session-clear`: removal of one or every binding of the session.
    SessionClear,
    /// `assume`: facts added to the assumptions of the session or put in their place.
    Assume,
    /// `assumptions`: the assumptions of the session, or the given scopes merged.
    Assumptions,
    /// `series-coeff`: one coefficient of a series that the session binds.
    SeriesCoeff,
    /// `col-len`: number of characters, elements or entries of a collection.
    ColLen,
    /// `col-elem`: element of a string, list or tuple at a zero-based position.
    ColElem,
    /// `col-slice`: half-open slice `[start, end)` of a string, list or tuple.
    ColSlice,
    /// `col-concat`: concatenation of two strings, two lists or two tuples.
    ColConcat,
    /// `col-equal`: three-valued structural equality of two values.
    ColEqual,
    /// `col-field`: value of a named field of a record.
    ColField,
    /// `col-lookup`: value of a key in a map.
    ColLookup,
    /// `col-contains`: whether a map has an entry for a key.
    ColContains,
    /// `literal`: value of a literal, collection, string, truth or expression.
    Literal,
    /// `iter-range`: lazy sequence of integers in a half-open range.
    IterRange,
    /// `iter-counter`: unbounded lazy sequence of integers from a start and step.
    IterCounter,
    /// `iter-repeat`: unbounded lazy sequence repeating one value.
    IterRepeat,
    /// `iter-list`: lazy sequence of the elements of a list.
    IterList,
    /// `iter-map`: lazy sequence of the results of a user function.
    IterMap,
    /// `iter-filter`: lazy sequence of the elements that a user function accepts.
    IterFilter,
    /// `iter-zip`: lazy sequence of pairs from two iterators.
    IterZip,
    /// `iter-product`: lazy Cartesian product of zero or more lists.
    IterProduct,
    /// `iter-permutations`: lazy sequence of ordered choices of positions from a list.
    IterPermutations,
    /// `iter-combinations`: lazy sequence of increasing choices of positions from a list.
    IterCombinations,
    /// `iter-collect`: list of all elements of a finite iterator.
    IterCollect,
    /// `iter-step`: one step of an iterator, as a record with next, status and optional value.
    IterStep,
    /// `encode-value`: canonical encoding of a value, as hexadecimal digits.
    EncodeValue,
    /// `decode-value`: value of an encoding that a string writes as hexadecimal digits.
    DecodeValue,
    /// `value-digest`: SHA-256 digest of the encoding of a value, as hexadecimal digits.
    ValueDigest,
    /// `program`: result of a program, which changes no session.
    Program,
    /// `fn`: user function bound to its name in the session.
    Fn,
    /// `call`: result of a call of a user function of the session.
    Call,
    /// `rand-stream`: random stream of a seed.
    RandStream,
    /// `rand-fork`: random stream of a label of a stream.
    RandFork,
    /// `rand-int`: uniform random integers between two bounds.
    RandInt,
    /// `rand-permute`: random permutation of a list.
    RandPermute,
    /// `deps`: direct session binding names read by a compiled unit.
    Deps,
}

/// The dispatch table: each operation and its name.
pub(super) const OPERATIONS: [(&str, CommandOperation); 108] = [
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
    ("roots", CommandOperation::Roots),
    ("count-roots", CommandOperation::CountRoots),
    ("refine", CommandOperation::Refine),
    ("fexpr", CommandOperation::Fexpr),
    ("simplify", CommandOperation::Simplify),
    ("factor", CommandOperation::Factor),
    ("apart", CommandOperation::Apart),
    ("f-refine", CommandOperation::FRefine),
    ("ask", CommandOperation::Ask),
    ("f-ask", CommandOperation::FAsk),
    ("poly-ring", CommandOperation::PolyRing),
    ("mpoly", CommandOperation::Mpoly),
    ("mdiv", CommandOperation::Mdiv),
    ("mgcd", CommandOperation::Mgcd),
    ("mfactor", CommandOperation::Mfactor),
    ("mp-at", CommandOperation::MpAt),
    ("msubs", CommandOperation::Msubs),
    ("mdiff", CommandOperation::Mdiff),
    ("f-diff", CommandOperation::FDiff),
    ("rat-diff", CommandOperation::RatDiff),
    ("f-series", CommandOperation::FSeries),
    ("alg", CommandOperation::Alg),
    ("alg-root", CommandOperation::AlgRoot),
    ("radical", CommandOperation::Radical),
    ("alg-compare", CommandOperation::AlgCompare),
    ("minpoly", CommandOperation::Minpoly),
    ("alg-at", CommandOperation::AlgAt),
    ("f-subs", CommandOperation::FSubs),
    ("subs", CommandOperation::Subs),
    ("at", CommandOperation::At),
    ("complex", CommandOperation::Complex),
    ("complex-roots", CommandOperation::ComplexRoots),
    ("complex-root", CommandOperation::ComplexRoot),
    ("conjugate", CommandOperation::Conjugate),
    ("norm2", CommandOperation::Norm2),
    ("principal-root", CommandOperation::PrincipalRoot),
    ("complex-minpoly", CommandOperation::ComplexMinpoly),
    ("complex-at", CommandOperation::ComplexAt),
    ("complex-equal", CommandOperation::ComplexEqual),
    ("complex-real", CommandOperation::ComplexReal),
    ("complex-imag", CommandOperation::ComplexImag),
    ("ineq", CommandOperation::Ineq),
    ("interval", CommandOperation::Interval),
    ("set", CommandOperation::Set),
    ("set-union", CommandOperation::SetUnion),
    ("set-intersect", CommandOperation::SetIntersect),
    ("set-difference", CommandOperation::SetDifference),
    ("set-complement", CommandOperation::SetComplement),
    ("contains", CommandOperation::Contains),
    ("rel-and", CommandOperation::RelAnd),
    ("rel-or", CommandOperation::RelOr),
    ("rel-not", CommandOperation::RelNot),
    ("number-field", CommandOperation::NumberField),
    ("field-element", CommandOperation::FieldElement),
    ("field-value", CommandOperation::FieldValue),
    ("precision", CommandOperation::Precision),
    ("ball", CommandOperation::Ball),
    ("round", CommandOperation::Round),
    ("approx", CommandOperation::Approx),
    ("session-set", CommandOperation::SessionSet),
    ("session-get", CommandOperation::SessionGet),
    ("session-vars", CommandOperation::SessionVars),
    ("session-clear", CommandOperation::SessionClear),
    ("assume", CommandOperation::Assume),
    ("assumptions", CommandOperation::Assumptions),
    ("series-coeff", CommandOperation::SeriesCoeff),
    ("col-len", CommandOperation::ColLen),
    ("col-elem", CommandOperation::ColElem),
    ("col-slice", CommandOperation::ColSlice),
    ("col-concat", CommandOperation::ColConcat),
    ("col-equal", CommandOperation::ColEqual),
    ("col-field", CommandOperation::ColField),
    ("col-lookup", CommandOperation::ColLookup),
    ("col-contains", CommandOperation::ColContains),
    ("literal", CommandOperation::Literal),
    ("iter-range", CommandOperation::IterRange),
    ("iter-counter", CommandOperation::IterCounter),
    ("iter-repeat", CommandOperation::IterRepeat),
    ("iter-list", CommandOperation::IterList),
    ("iter-map", CommandOperation::IterMap),
    ("iter-filter", CommandOperation::IterFilter),
    ("iter-zip", CommandOperation::IterZip),
    ("iter-product", CommandOperation::IterProduct),
    ("iter-permutations", CommandOperation::IterPermutations),
    ("iter-combinations", CommandOperation::IterCombinations),
    ("iter-collect", CommandOperation::IterCollect),
    ("iter-step", CommandOperation::IterStep),
    ("encode-value", CommandOperation::EncodeValue),
    ("decode-value", CommandOperation::DecodeValue),
    ("value-digest", CommandOperation::ValueDigest),
    ("program", CommandOperation::Program),
    ("fn", CommandOperation::Fn),
    ("call", CommandOperation::Call),
    ("rand-stream", CommandOperation::RandStream),
    ("rand-fork", CommandOperation::RandFork),
    ("rand-int", CommandOperation::RandInt),
    ("rand-permute", CommandOperation::RandPermute),
    ("deps", CommandOperation::Deps),
];

/// The signature with one required role `"embedding"`.
const EMBEDDING_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("embedding", RolePresence::Required, "input")],
};

/// The signature with one required role `"field"`.
const FIELD_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "field",
        RolePresence::Required,
        "field_input",
    )],
};

/// The signature with one required role `"divisor"`.
const DIVREM_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("divisor", RolePresence::Required, "input")],
};

/// The signature with one required role `"right"`, an expression.
const RIGHT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("right", RolePresence::Required, "input")],
};

/// The signature with one required role `"right"`, a real set.
const SET_RIGHT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("right", RolePresence::Required, "set_input")],
};

/// The signature with one required role `"right"`, a condition.
const CONDITION_RIGHT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "right",
        RolePresence::Required,
        "condition_input",
    )],
};

/// The signature with one required role `"inner"`.
const COMPOSE_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("inner", RolePresence::Required, "input")],
};

/// The signature with optional roles `"lower"` and `"upper"`.
const COUNT_ROOTS_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("lower", RolePresence::Optional, "input"),
        RoleMeta::new("upper", RolePresence::Optional, "input"),
    ],
};

/// The signature with one required role `"width"`.
const REFINE_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("width", RolePresence::Required, "input")],
};

/// The signature with one optional role `"scope"`.
const SCOPE_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "scope",
        RolePresence::Optional,
        "scope_input",
    )],
};

/// The signature with a required `"property"` role and an optional `"scope"` role.
const PROPERTY_AND_SCOPE_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("property", RolePresence::Required, "property"),
        RoleMeta::new("scope", RolePresence::Optional, "scope_input"),
    ],
};

/// The signature with required `"variables"` and `"monomial_order"` roles.
const MULTIVARIATE_RING_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("variables", RolePresence::Required, "symbols"),
        RoleMeta::new("monomial_order", RolePresence::Required, "monomial_order"),
    ],
};

/// The signature of `mdiv`: required `"variables"`, required `"monomial_order"`,
/// and repeatable `"divisor"`.
const MDIV_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("variables", RolePresence::Required, "symbols"),
        RoleMeta::new("monomial_order", RolePresence::Required, "monomial_order"),
        RoleMeta::new("divisor", RolePresence::Repeatable, "input"),
    ],
};

/// The signature of `mgcd`: required `"variables"`, required `"monomial_order"`,
/// and required `"right"`.
const MGCD_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("variables", RolePresence::Required, "symbols"),
        RoleMeta::new("monomial_order", RolePresence::Required, "monomial_order"),
        RoleMeta::new("right", RolePresence::Required, "input"),
    ],
};

/// The signature of `mp-at`: required `"variables"`, required `"monomial_order"`,
/// and repeatable `"value"`.
const MP_AT_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("variables", RolePresence::Required, "symbols"),
        RoleMeta::new("monomial_order", RolePresence::Required, "monomial_order"),
        RoleMeta::new("value", RolePresence::Repeatable, "input"),
    ],
};

/// The signature of `msubs`: required `"variables"`, required `"monomial_order"`,
/// and repeatable `"binding"`.
const MSUBS_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("variables", RolePresence::Required, "symbols"),
        RoleMeta::new("monomial_order", RolePresence::Required, "monomial_order"),
        RoleMeta::new("binding", RolePresence::Repeatable, "binding"),
    ],
};

/// The signature of `f-diff`: optional `"scope"` and optional `"order"`.
const F_DIFF_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("scope", RolePresence::Optional, "scope_input"),
        RoleMeta::new("order", RolePresence::Optional, "input"),
    ],
};

/// The signature of `f-series`: optional `"scope"`, required `"center"`, and
/// required `"order"`.
const F_SERIES_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("scope", RolePresence::Optional, "scope_input"),
        RoleMeta::new("center", RolePresence::Required, "input"),
        RoleMeta::new("order", RolePresence::Required, "input"),
    ],
};

/// The signature of `alg-root`: required `"index"`.
const ALG_ROOT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("index", RolePresence::Required, "input")],
};

/// The signature of `radical`: required `"degree"`.
const RADICAL_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("degree", RolePresence::Required, "input")],
};

/// The signature of `alg-at`: required `"point"`.
const ALG_AT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("point", RolePresence::Required, "input")],
};

/// The signature of `f-subs`: optional `"scope"` and zero or more `"binding"`
/// operands.
const F_SUBS_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("scope", RolePresence::Optional, "scope_input"),
        RoleMeta::new("binding", RolePresence::Repeatable, "binding"),
    ],
};

/// The signature of `subs`: one or more required `"binding"` operands.
const SUBS_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "binding",
        RolePresence::RequiredRepeatable,
        "binding",
    )],
};

/// The signature of `at`: one required `"point"` operand.
const AT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("point", RolePresence::Required, "input")],
};

/// The signature of `precision`: required `"rounding"` and optional paired
/// tolerances, guard bits, and `"max_iterations"`.
const PRECISION_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("rounding", RolePresence::Required, "rounding"),
        RoleMeta::new("abs_tolerance", RolePresence::Optional, "input"),
        RoleMeta::new("rel_tolerance", RolePresence::Optional, "input"),
        RoleMeta::new("initial_guard_bits", RolePresence::Optional, "u32"),
        RoleMeta::new("max_guard_bits", RolePresence::Optional, "u32"),
        RoleMeta::new("max_iterations", RolePresence::Optional, "usize"),
    ],
};

/// The signature of `ball`: required `"real_lower"` and `"real_upper"`, and
/// optional paired `"imag_lower"` and `"imag_upper"`.
const BALL_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("real_lower", RolePresence::Required, "input"),
        RoleMeta::new("real_upper", RolePresence::Required, "input"),
        RoleMeta::new("imag_lower", RolePresence::Optional, "input"),
        RoleMeta::new("imag_upper", RolePresence::Optional, "input"),
    ],
};

/// The signature of `round`: required `"bits"` and `"rounding"`.
const ROUND_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("bits", RolePresence::Required, "u32"),
        RoleMeta::new("rounding", RolePresence::Required, "rounding"),
    ],
};

/// The signature of `approx`: required `"precision"`, required `"scope"`, and
/// repeatable `"binding"` (`NAME = EXPR` or ball literal), giving arity >= 3.
const APPROX_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("precision", RolePresence::Required, "precision"),
        RoleMeta::new("scope", RolePresence::Required, "scope_input"),
        RoleMeta::new("binding", RolePresence::Repeatable, "binding"),
    ],
};

/// The signature of `col-elem`: required `"position"`, a literal input.
const COL_POSITION_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "position",
        RolePresence::Required,
        "literal_input",
    )],
};

/// The signature of `col-slice`: required `"start"` and `"end"`, literal inputs.
const COL_SLICE_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("start", RolePresence::Required, "literal_input"),
        RoleMeta::new("end", RolePresence::Required, "literal_input"),
    ],
};

/// The signature of `col-concat`, `col-equal` and `iter-zip`: required
/// `"right"`, a literal input.
const COL_RIGHT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "right",
        RolePresence::Required,
        "literal_input",
    )],
};

/// The signature of `col-field`: required `"field"`, an identifier.
const COL_FIELD_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("field", RolePresence::Required, "identifier")],
};

/// The signature of `col-lookup` and `col-contains`: required `"key"`, a literal
/// input.
const COL_KEY_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "key",
        RolePresence::Required,
        "literal_input",
    )],
};

/// The signature of `iter-map` and `iter-filter`: required `"function"`, a literal
/// input.
const ITER_FUNCTION_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "function",
        RolePresence::Required,
        "literal_input",
    )],
};

/// The signature of `iter-range`: required `"end"` and optional `"step"`,
/// literal inputs.
const ITER_RANGE_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("end", RolePresence::Required, "literal_input"),
        RoleMeta::new("step", RolePresence::Optional, "literal_input"),
    ],
};

/// The signature of `iter-counter`: optional `"step"`, a literal input.
const ITER_STEP_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "step",
        RolePresence::Optional,
        "literal_input",
    )],
};

/// The signature of `iter-product`: repeatable `"source"`, literal inputs.
const ITER_PRODUCT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "source",
        RolePresence::Repeatable,
        "literal_input",
    )],
};

/// The signature of `iter-permutations` and `iter-combinations`: required
/// `"count"`, a literal input.
const ITER_COUNT_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "count",
        RolePresence::Required,
        "literal_input",
    )],
};

/// The signature of `rand-stream`: optional `"algorithm"`, the name of a
/// generator.
const RAND_STREAM_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "algorithm",
        RolePresence::Optional,
        "random_algorithm",
    )],
};

/// The signature of `rand-fork`: required `"label"`, a literal input.
const RAND_FORK_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "label",
        RolePresence::Required,
        "literal_input",
    )],
};

/// The signature of `rand-int`: required `"low"` and `"high"` and optional
/// `"count"`, literal inputs.
const RAND_INT_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("low", RolePresence::Required, "literal_input"),
        RoleMeta::new("high", RolePresence::Required, "literal_input"),
        RoleMeta::new("count", RolePresence::Optional, "literal_input"),
    ],
};

/// The signature of `rand-permute`: required `"stream"`, a literal input.
const RAND_PERMUTE_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "stream",
        RolePresence::Required,
        "literal_input",
    )],
};

/// The names of the nested categories: the fixed steps of the library that
/// an operation enters and that are not operations of the dispatch table. A
/// nested frame of an error takes the name of the operation that its step
/// is, or one of these names; no category name is the name of an operation.
pub(super) const CATEGORY_NAMES: [&str; 3] =
    ["algebraic-evaluation", "complex-embedding", "membership"];

/// The most nested frames that an error of a request has, the frames after
/// its entry frame.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "only the unit tests read the nested-frame bound constant"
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
        "unknown operation: the operations of this release are eval, expand, diff, divrem, gcd, gcdex, resultant, discriminant, compose, squarefree, roots, count-roots, refine, fexpr, simplify, factor, apart, f-refine, ask, f-ask, poly-ring, mpoly, mdiv, mgcd, mfactor, mp-at, msubs, mdiff, f-diff, rat-diff, f-series, alg, alg-root, radical, alg-compare, minpoly, alg-at, f-subs, subs, at, complex, complex-roots, complex-root, conjugate, norm2, principal-root, complex-minpoly, complex-at, complex-equal, complex-real, complex-imag, ineq, interval, set, set-union, set-intersect, set-difference, set-complement, contains, rel-and, rel-or, rel-not, number-field, field-element, field-value, precision, ball, round, approx, session-set, session-get, session-vars, session-clear, assume, assumptions, series-coeff, col-len, col-elem, col-slice, col-concat, col-equal, col-field, col-lookup, col-contains, literal, iter-range, iter-counter, iter-repeat, iter-list, iter-map, iter-filter, iter-zip, iter-product, iter-permutations, iter-combinations, iter-collect, iter-step, encode-value, decode-value, value-digest, program, fn, call, rand-stream, rand-fork, rand-int, rand-permute and deps",
    ))
}

/// The signature of `operation`.
pub(super) const fn signature(operation: CommandOperation) -> Signature {
    match operation {
        CommandOperation::Eval
        | CommandOperation::Expand
        | CommandOperation::Diff
        | CommandOperation::Discriminant
        | CommandOperation::Squarefree
        | CommandOperation::Roots
        | CommandOperation::Simplify
        | CommandOperation::Factor
        | CommandOperation::Apart
        | CommandOperation::RatDiff
        | CommandOperation::Alg
        | CommandOperation::Minpoly
        | CommandOperation::Complex
        | CommandOperation::ComplexRoots
        | CommandOperation::Conjugate
        | CommandOperation::Norm2
        | CommandOperation::ComplexMinpoly
        | CommandOperation::ComplexReal
        | CommandOperation::ComplexImag
        | CommandOperation::Ineq
        | CommandOperation::Interval
        | CommandOperation::Set
        | CommandOperation::SetComplement
        | CommandOperation::RelNot
        | CommandOperation::ColLen
        | CommandOperation::Literal
        | CommandOperation::IterRepeat
        | CommandOperation::IterList
        | CommandOperation::IterCollect
        | CommandOperation::IterStep
        | CommandOperation::EncodeValue
        | CommandOperation::DecodeValue
        | CommandOperation::ValueDigest
        | CommandOperation::Program
        | CommandOperation::Fn
        | CommandOperation::Call => Signature::INPUT_ONLY,
        CommandOperation::Divrem => DIVREM_SIGNATURE,
        CommandOperation::Gcd
        | CommandOperation::Gcdex
        | CommandOperation::Resultant
        | CommandOperation::AlgCompare
        | CommandOperation::ComplexEqual => RIGHT_SIGNATURE,
        CommandOperation::SetUnion
        | CommandOperation::SetIntersect
        | CommandOperation::SetDifference => SET_RIGHT_SIGNATURE,
        CommandOperation::RelAnd | CommandOperation::RelOr => CONDITION_RIGHT_SIGNATURE,
        CommandOperation::Compose => COMPOSE_SIGNATURE,
        CommandOperation::CountRoots => COUNT_ROOTS_SIGNATURE,
        CommandOperation::Refine => REFINE_SIGNATURE,
        CommandOperation::Fexpr | CommandOperation::FRefine => SCOPE_SIGNATURE,
        CommandOperation::FDiff => F_DIFF_SIGNATURE,
        CommandOperation::FSeries => F_SERIES_SIGNATURE,
        CommandOperation::Ask | CommandOperation::FAsk => PROPERTY_AND_SCOPE_SIGNATURE,
        CommandOperation::PolyRing
        | CommandOperation::Mpoly
        | CommandOperation::Mfactor
        | CommandOperation::Mdiff => MULTIVARIATE_RING_SIGNATURE,
        CommandOperation::Mdiv => MDIV_SIGNATURE,
        CommandOperation::Mgcd => MGCD_SIGNATURE,
        CommandOperation::MpAt => MP_AT_SIGNATURE,
        CommandOperation::Msubs => MSUBS_SIGNATURE,
        CommandOperation::AlgRoot | CommandOperation::ComplexRoot => ALG_ROOT_SIGNATURE,
        CommandOperation::Radical | CommandOperation::PrincipalRoot => RADICAL_SIGNATURE,
        CommandOperation::AlgAt | CommandOperation::ComplexAt => ALG_AT_SIGNATURE,
        CommandOperation::FSubs => F_SUBS_SIGNATURE,
        CommandOperation::Subs => SUBS_SIGNATURE,
        CommandOperation::At | CommandOperation::Contains => AT_SIGNATURE,
        CommandOperation::NumberField => EMBEDDING_SIGNATURE,
        CommandOperation::FieldElement | CommandOperation::FieldValue => FIELD_SIGNATURE,
        CommandOperation::Precision => PRECISION_SIGNATURE,
        CommandOperation::Ball => BALL_SIGNATURE,
        CommandOperation::Round => ROUND_SIGNATURE,
        CommandOperation::Approx => APPROX_SIGNATURE,
        CommandOperation::SessionSet => super::session::SET_SIGNATURE,
        CommandOperation::SessionGet => super::session::GET_SIGNATURE,
        CommandOperation::SessionVars => super::session::VARS_SIGNATURE,
        CommandOperation::SessionClear => super::session::CLEAR_SIGNATURE,
        CommandOperation::Assume => super::session::ASSUME_SIGNATURE,
        CommandOperation::Assumptions => super::session::ASSUMPTIONS_SIGNATURE,
        CommandOperation::SeriesCoeff => super::session::SERIES_COEFF_SIGNATURE,
        CommandOperation::ColElem => COL_POSITION_SIGNATURE,
        CommandOperation::ColSlice => COL_SLICE_SIGNATURE,
        CommandOperation::ColConcat | CommandOperation::ColEqual | CommandOperation::IterZip => {
            COL_RIGHT_SIGNATURE
        }
        CommandOperation::ColField => COL_FIELD_SIGNATURE,
        CommandOperation::ColLookup | CommandOperation::ColContains => COL_KEY_SIGNATURE,
        CommandOperation::IterRange => ITER_RANGE_SIGNATURE,
        CommandOperation::RandStream => RAND_STREAM_SIGNATURE,
        CommandOperation::RandFork => RAND_FORK_SIGNATURE,
        CommandOperation::RandInt => RAND_INT_SIGNATURE,
        CommandOperation::RandPermute => RAND_PERMUTE_SIGNATURE,
        CommandOperation::Deps => super::dependencies::DEPS_SIGNATURE,
        CommandOperation::IterMap | CommandOperation::IterFilter => ITER_FUNCTION_SIGNATURE,
        CommandOperation::IterCounter => ITER_STEP_SIGNATURE,
        CommandOperation::IterProduct => ITER_PRODUCT_SIGNATURE,
        CommandOperation::IterPermutations | CommandOperation::IterCombinations => {
            ITER_COUNT_SIGNATURE
        }
    }
}

/// Whether `operation` runs only through
/// [`Session::execute`](crate::session::Session::execute).
pub(super) const fn requires_session(operation: CommandOperation) -> bool {
    matches!(
        operation,
        CommandOperation::SessionSet
            | CommandOperation::SessionGet
            | CommandOperation::SessionVars
            | CommandOperation::SessionClear
            | CommandOperation::Assume
            | CommandOperation::Assumptions
            | CommandOperation::SeriesCoeff
            | CommandOperation::Fn
            | CommandOperation::Call
    )
}

/// Whether `operation` commits a change of the session that runs it.
pub(super) const fn mutates(operation: CommandOperation) -> bool {
    matches!(
        operation,
        CommandOperation::SessionSet
            | CommandOperation::SessionClear
            | CommandOperation::Assume
            | CommandOperation::Fn
    )
}

/// The error of an operation that needs a session and has none, with a fixed
/// message that does not name the operation.
pub(super) fn session_required() -> Error {
    Error::new(
        FaultKind::Unsupported,
        None,
        "the operation needs a session, and this entry runs requests without one",
    )
}

/// Runs `operation`, named `name` in the table, on `request` outside a
/// session: steps 3 to 8 of the order of a request.
pub(super) fn run(
    name: &'static str,
    operation: CommandOperation,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let table = operands::check_table(name, &signature(operation), &request.operands, context)?;
    run_checked(name, operation, table, request, context)
}

/// Steps 5 to 8 of the order of a request: runs `operation` on `request`,
/// whose operand table gave `table`. The errors carry the entry frame of
/// `name`, the operation of the request, which `session-set` is for the
/// operation that it runs.
pub(super) fn run_checked(
    name: &'static str,
    operation: CommandOperation,
    table: Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let table = Table {
        binds: binds(operation, request),
        ..table
    };
    settled(operate(name, operation, &table, request, context))
}

/// What `operation` binds in the operands of `request`. `f-subs` and `approx` check the
/// facts that the input has used about a name of their `binding` with its value, so they
/// bind nothing here, and the input of a minimal polynomial is a number.
const fn binds(operation: CommandOperation, request: &Request) -> Binds<'_> {
    use CommandOperation as Op;
    match operation {
        Op::Divrem | Op::Gcd | Op::Gcdex | Op::Resultant | Op::Compose => {
            Binds::Operands(request.variable.as_str())
        }
        Op::Mpoly | Op::Mdiv | Op::Mgcd | Op::Mfactor | Op::MpAt | Op::Msubs | Op::Mdiff => {
            Binds::Ring
        }
        Op::Subs => Binds::Left,
        Op::Minpoly | Op::ComplexMinpoly => Binds::Nothing,
        _ if reads_variable(operation) => Binds::Input(request.variable.as_str()),
        _ => Binds::Nothing,
    }
}

/// The answer of `operation` on `request` with the operand table `table`, or why it has
/// stopped.
fn operate(
    name: &'static str,
    operation: CommandOperation,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    match operation {
        CommandOperation::Eval => eval(name, table, request, context),
        CommandOperation::Expand => expand(name, table, request, context),
        CommandOperation::Diff => diff(name, table, request, context),
        CommandOperation::Divrem => divrem(name, table, request, context),
        CommandOperation::Gcd => gcd(name, table, request, context),
        CommandOperation::Gcdex => gcdex(name, table, request, context),
        CommandOperation::Resultant => resultant(name, table, request, context),
        CommandOperation::Discriminant => discriminant(name, table, request, context),
        CommandOperation::Compose => compose(name, table, request, context),
        CommandOperation::Squarefree => squarefree(name, table, request, context),
        CommandOperation::Roots => roots(name, table, request, context),
        CommandOperation::CountRoots => count_roots(name, table, request, context),
        CommandOperation::Refine => refine(name, table, request, context),
        CommandOperation::Fexpr => fexpr(name, table, request, context),
        CommandOperation::Simplify => simplify(name, table, request, context),
        CommandOperation::Factor => factor(name, table, request, context),
        CommandOperation::Apart => apart(name, table, request, context),
        CommandOperation::FRefine => f_refine(name, table, request, context),
        CommandOperation::Ask => ask(name, table, request, context),
        CommandOperation::FAsk => f_ask(name, table, request, context),
        CommandOperation::PolyRing => super::multivariate::poly_ring(name, table, request, context),
        CommandOperation::Mpoly => super::multivariate::mpoly(name, table, request, context),
        CommandOperation::Mdiv => super::multivariate::mdiv(name, table, request, context),
        CommandOperation::Mgcd => super::multivariate::mgcd(name, table, request, context),
        CommandOperation::Mfactor => super::multivariate::mfactor(name, table, request, context),
        CommandOperation::MpAt => super::multivariate::mp_at(name, table, request, context),
        CommandOperation::Msubs => super::multivariate::msubs(name, table, request, context),
        CommandOperation::Mdiff => super::multivariate::mdiff(name, table, request, context),
        CommandOperation::FDiff => f_diff(name, table, request, context),
        CommandOperation::RatDiff => rat_diff(name, table, request, context),
        CommandOperation::FSeries => f_series(name, table, request, context),
        CommandOperation::Alg => alg(name, table, request, context),
        CommandOperation::AlgRoot => alg_root(name, table, request, context),
        CommandOperation::Radical => radical(name, table, request, context),
        CommandOperation::AlgCompare => alg_compare(name, table, request, context),
        CommandOperation::Minpoly => minpoly(name, table, request, context),
        CommandOperation::AlgAt => alg_at(name, table, request, context),
        CommandOperation::FSubs => f_subs(name, table, request, context),
        CommandOperation::Subs => subs(name, table, request, context),
        CommandOperation::At => at(name, table, request, context),
        CommandOperation::Complex => complex(name, table, request, context),
        CommandOperation::ComplexRoots => complex_roots(name, table, request, context),
        CommandOperation::ComplexRoot => complex_root(name, table, request, context),
        CommandOperation::Conjugate => conjugate(name, table, request, context),
        CommandOperation::Norm2 => norm2(name, table, request, context),
        CommandOperation::PrincipalRoot => principal_root(name, table, request, context),
        CommandOperation::ComplexMinpoly => complex_minpoly(name, table, request, context),
        CommandOperation::ComplexAt => complex_at(name, table, request, context),
        CommandOperation::ComplexEqual => complex_equal(name, table, request, context),
        CommandOperation::ComplexReal => complex_real(name, table, request, context),
        CommandOperation::ComplexImag => complex_imag(name, table, request, context),
        CommandOperation::Ineq => ineq(name, table, request, context),
        CommandOperation::Interval => interval(name, table, request, context),
        CommandOperation::Set => set(name, table, request, context),
        CommandOperation::SetUnion => set_union(name, table, request, context),
        CommandOperation::SetIntersect => set_intersect(name, table, request, context),
        CommandOperation::SetDifference => set_difference(name, table, request, context),
        CommandOperation::SetComplement => set_complement(name, table, request, context),
        CommandOperation::Contains => contains(name, table, request, context),
        CommandOperation::RelAnd => rel_and(name, table, request, context),
        CommandOperation::RelOr => rel_or(name, table, request, context),
        CommandOperation::RelNot => rel_not(name, table, request, context),
        CommandOperation::NumberField => number_field(name, table, request, context),
        CommandOperation::FieldElement => field_element(name, table, request, context),
        CommandOperation::FieldValue => field_value(name, table, request, context),
        CommandOperation::Precision => super::numerical::precision(name, table, request, context),
        CommandOperation::Ball => super::numerical::ball(name, table, request, context),
        CommandOperation::Round => super::numerical::round(name, table, request, context),
        CommandOperation::Approx => super::numerical::approx(name, table, request, context),
        CommandOperation::ColLen => super::collection::col_len(name, table, request, context),
        CommandOperation::ColElem => super::collection::col_elem(name, table, request, context),
        CommandOperation::ColSlice => super::collection::col_slice(name, table, request, context),
        CommandOperation::ColConcat => super::collection::col_concat(name, table, request, context),
        CommandOperation::ColEqual => super::collection::col_equal(name, table, request, context),
        CommandOperation::ColField => super::collection::col_field(name, table, request, context),
        CommandOperation::ColLookup => super::collection::col_lookup(name, table, request, context),
        CommandOperation::ColContains => {
            super::collection::col_contains(name, table, request, context)
        }
        CommandOperation::Literal => super::collection::literal(name, table, request, context),
        CommandOperation::IterRange => super::iterator::iter_range(name, table, request, context),
        CommandOperation::IterCounter => {
            super::iterator::iter_counter(name, table, request, context)
        }
        CommandOperation::IterRepeat => super::iterator::iter_repeat(name, table, request, context),
        CommandOperation::IterList => super::iterator::iter_list(name, table, request, context),
        CommandOperation::IterMap => super::iterator::iter_map(name, table, request, context),
        CommandOperation::IterFilter => super::iterator::iter_filter(name, table, request, context),
        CommandOperation::IterZip => super::iterator::iter_zip(name, table, request, context),
        CommandOperation::IterProduct => {
            super::iterator::iter_product(name, table, request, context)
        }
        CommandOperation::IterPermutations => {
            super::iterator::iter_permutations(name, table, request, context)
        }
        CommandOperation::IterCombinations => {
            super::iterator::iter_combinations(name, table, request, context)
        }
        CommandOperation::IterCollect => {
            super::iterator::iter_collect(name, table, request, context)
        }
        CommandOperation::IterStep => super::iterator::iter_step(name, table, request, context),
        CommandOperation::EncodeValue => super::encoding::encode(name, table, request, context),
        CommandOperation::DecodeValue => super::encoding::decode(name, table, request, context),
        CommandOperation::ValueDigest => super::encoding::digest(name, table, request, context),
        CommandOperation::Program => super::program::program(name, table, request, context),
        CommandOperation::RandStream => super::random::rand_stream(name, table, request, context),
        CommandOperation::RandFork => super::random::rand_fork(name, table, request, context),
        CommandOperation::RandInt => super::random::rand_int(name, table, request, context),
        CommandOperation::RandPermute => super::random::rand_permute(name, table, request, context),
        CommandOperation::Deps => super::dependencies::deps(name, table, request, context),
        CommandOperation::SessionSet
        | CommandOperation::SessionGet
        | CommandOperation::SessionVars
        | CommandOperation::SessionClear
        | CommandOperation::Assume
        | CommandOperation::Assumptions
        | CommandOperation::SeriesCoeff
        | CommandOperation::Fn
        | CommandOperation::Call => Err(session_required().into()),
    }
}

/// `eval`: the canonical term of a closed input (no free symbols); the
/// variable of the request is not read.
fn eval(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    if term.as_number().is_some() || !operands::in_operand(term.has_free_symbol(context), name, 0)?
    {
        Ok(Settled::Value(Answer::Term(term)))
    } else {
        Err(operands::at_operand(
            Error::new(
                FaultKind::UnknownSymbol,
                None,
                "eval requires a closed term, and the input holds a free symbol, which has no value",
            ).into(),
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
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
) -> Reading<Settled<Answer>> {
    let (ring, polynomial) = read_unary_polynomial(name, table, request, context)?;
    let decomposition = operands::in_operand(
        algebra::yun_squarefree(&ring, &polynomial, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::Squarefree(decomposition)))
}

/// `roots`: exact real root isolation in $\mathbb{Q}[x]$.
fn roots(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (ring, polynomial) = read_unary_polynomial(name, table, request, context)?;
    let isolated = operands::in_operand(
        real_roots::isolate_real_roots(&ring, &polynomial, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::Roots(isolated)))
}

/// `count-roots`: closed-interval real root counting in $\mathbb{Q}[x]$.
fn count_roots(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let operands = operands::read(name, table, request, context)?;
    let polynomial = operands::in_operand(ring.expand(&operands.input, context), name, 0)?;
    let lower = read_optional_number(name, table, &operands.roles, 0)?;
    let upper = read_optional_number(name, table, &operands.roles, 1)?;
    let count = operands::in_operand(
        real_roots::count_real_roots(&polynomial, lower.as_ref(), upper.as_ref(), context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::RootCount(count)))
}

/// `refine`: isolates real roots in $\mathbb{Q}[x]$, or takes a stored list of
/// them, and narrows all open intervals to at most `width`.
fn refine(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (ring, input, roles) = read_roots::<RealRoots>(name, table, request, context)?;
    let width = read_required_number(name, table, &roles, 0)?;
    let refined = match input {
        Input::Stored(roots) => roots.refine(&width, context),
        Input::Written(polynomial) => real_roots::isolate_real_roots(&ring, &polynomial, context)
            .and_then(|roots| roots.refine(&width, context)),
    };
    let refined = operands::in_operand(refined, name, 0)?;
    Ok(Settled::Value(Answer::Roots(refined)))
}

/// `fexpr`: builds a `FunctionValue` from the input and optional `scope`
/// operand; the variable of the request is not read.
fn fexpr(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let function =
        operands::in_operand(FunctionText::read(table, &request.input, context), name, 0)?;
    let written = read_optional_scope(name, table, 0, context)?;
    let scope = merge_session_scope(name, table, written, context)?;
    let value = operands::in_operand(function.build(table, scope, context), name, 0)?;
    Ok(Settled::Value(Answer::FunctionValue(value)))
}

/// `simplify`: canonicalizes the input in the term core without removing
/// negative-exponent witnesses, or returns the stored value that it names; the
/// variable of the request is not read.
fn simplify(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let text = request.input.as_str();
    let stored = stored::stored_if(table, text, returned_whole, context);
    let answer = match operands::in_operand(stored, name, 0)? {
        Some(value) => value
            .clone_checked(context)
            .and_then(|value| answer_of(value, context))
            .map_err(Stop::from),
        None => operands::read_term(table, text, context).map(Answer::Term),
    };
    Ok(Settled::Value(operands::in_operand(answer, name, 0)?))
}

/// `value`, when `simplify` returns a value of its kind as it is; `None` for a
/// kind whose values it reads as the terms that stand for them.
fn returned_whole(value: &Value) -> Option<&Value> {
    let is_read = matches!(
        value.kind_name(),
        "term" | "rational-function" | "factorization" | "squarefree"
    );
    (!is_read).then_some(value)
}

/// `factor`: complete univariate polynomial factorization in $\mathbb{Q}[x]$.
fn factor(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (ring, polynomial) = read_unary_polynomial(name, table, request, context)?;
    let settled = operands::in_operand(
        algebra::factor_univariate(&ring, &polynomial, context),
        name,
        0,
    )?;
    match settled {
        Settled::Value(factorization) => Ok(Settled::Value(Answer::Factorization(factorization))),
        Settled::State(state) => Ok(Settled::State(state)),
    }
}

/// `apart`: partial fraction decomposition of a univariate rational function
/// over $\mathbb{Q}$.
fn apart(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let term = operands::read(name, table, request, context)?.input;
    let rational = operands::in_operand(
        algebra::RationalFunction::from_term(&ring, &term, context),
        name,
        0,
    )?;
    let settled = operands::in_operand(algebra::partial_fractions(&rational, context), name, 0)?;
    match settled {
        Settled::Value(pf) => Ok(Settled::Value(Answer::PartialFractions(pf))),
        Settled::State(state) => Ok(Settled::State(state)),
    }
}

/// `f-refine`: builds a `FunctionValue` from the input and optional
/// `scope` operand, then applies scoped local normalization via
/// `FunctionValue::refine`; the variable of the request is not read.
fn f_refine(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let function =
        operands::in_operand(FunctionText::read(table, &request.input, context), name, 0)?;
    let written = read_optional_scope(name, table, 0, context)?;
    let scope = merge_session_scope(name, table, written, context)?;
    let value = operands::in_operand(function.build(table, scope, context), name, 0)?;
    let refined = operands::in_operand(value.refine(&Assumptions::new(), context), name, 0)?;
    Ok(Settled::Value(Answer::FunctionValue(refined)))
}

/// `ask`: parses the input into a canonical [`Term`] and queries whether it
/// satisfies the required `property` under an optional `scope`; the
/// variable of the request is not read.
fn ask(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let term = operands::in_operand(operands::read_term(table, &request.input, context), name, 0)?;
    let property = read_required_property(name, table, 0, context)?;
    let written = read_optional_scope(name, table, 1, context)?;
    let scope = merge_session_scope(name, table, written, context)?;
    let (truth, evidence) = operands::in_operand(scope.query(&term, property, context), name, 0)?;
    let answer = operands::in_operand(QueryAnswer::new(truth, evidence, None, scope), name, 0)?;
    Ok(Settled::Value(Answer::Query(answer)))
}

/// `f-ask`: builds a `FunctionValue` from the input and optional
/// `scope` without auto-rewriting, then queries its canonical term against the
/// required `property` and returns its domain condition, joined with that of the
/// negative powers that the term still writes, since the answer does not show the
/// term; the variable of the request is not read.
fn f_ask(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let function =
        operands::in_operand(FunctionText::read(table, &request.input, context), name, 0)?;
    let property = read_required_property(name, table, 0, context)?;
    let written = read_optional_scope(name, table, 1, context)?;
    let scope = merge_session_scope(name, table, written, context)?;
    let value = operands::in_operand(function.build(table, scope, context), name, 0)?;
    let (truth, evidence) = operands::in_operand(
        value.assumptions().query(value.term(), property, context),
        name,
        0,
    )?;
    let condition = operands::in_operand(value.condition_with_written_poles(context), name, 0)?;
    let answer = operands::in_operand(
        QueryAnswer::new(
            truth,
            evidence,
            Some(condition),
            value.assumptions().clone(),
        ),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::Query(answer)))
}

/// `f-diff`: builds a `FunctionValue` from the input and optional
/// `scope` operand, then differentiates it with respect to `request.variable`
/// `order` times (defaulting to `1`) via `FunctionValue::differentiate`.
fn f_diff(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    // Step 5: validate and charge `request.variable` without building a ring.
    if let Err(error) = crate::term::check_name(&request.variable) {
        return Err(variable_error(error).into());
    }
    context.charge((request.variable.len() as u64).saturating_add(1))?;
    // Step 6: check total operand bytes when the operand table is non-empty.
    operands::start(name, table, request, context)?;
    // Step 7: read operands in signature order: input, optional scope, optional order.
    let function =
        operands::in_operand(FunctionText::read(table, &request.input, context), name, 0)?;
    let written = read_optional_scope(name, table, 0, context)?;
    let order = read_optional_order(name, table, 1, context)?;
    // Step 8: build FunctionValue and differentiate without auto-refinement.
    let scope = merge_session_scope(name, table, written, context)?;
    let value = operands::in_operand(function.build(table, scope, context), name, 0)?;
    let result = operands::in_operand(
        value.differentiate(&request.variable, order, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::FunctionValue(result)))
}

/// `rat-diff`: exact derivative of a univariate rational function over
/// $\mathbb{Q}$ with respect to `request.variable`.
fn rat_diff(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let term = operands::read(name, table, request, context)?.input;
    let rational = operands::in_operand(
        algebra::RationalFunction::from_term(&ring, &term, context),
        name,
        0,
    )?;
    let derivative = operands::in_operand(rational.derivative(context), name, 0)?;
    Ok(Settled::Value(Answer::RationalFunction(derivative)))
}

/// `f-series`: builds a `FunctionValue` from the input and optional
/// `scope` operand, then expands it as a truncated Taylor or Laurent series in
/// `request.variable` about the closed `center` term up to remainder order
/// `order` via `FunctionValue::series`.
fn f_series(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    // Step 5: validate and charge `request.variable` without building a ring.
    if let Err(error) = crate::term::check_name(&request.variable) {
        return Err(variable_error(error).into());
    }
    context.charge((request.variable.len() as u64).saturating_add(1))?;
    // Step 6: check total operand bytes when the operand table is non-empty.
    operands::start(name, table, request, context)?;
    // Step 7: read operands in signature order: input, optional scope,
    // required center, required order.
    let function =
        operands::in_operand(FunctionText::read(table, &request.input, context), name, 0)?;
    let written = read_optional_scope(name, table, 0, context)?;
    let center = read_required_center(name, table, 1, context)?;
    let order = read_required_series_order(name, table, 2, context)?;
    // Step 8: build FunctionValue and expand without auto-refinement.
    let scope = merge_session_scope(name, table, written, context)?;
    let value = operands::in_operand(function.build(table, scope, context), name, 0)?;
    let expansion = operands::in_operand(
        value.series(&request.variable, &center, order, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::Series(expansion)))
}

/// `alg`: evaluates a closed real algebraic expression to its canonical
/// [`RealAlgebraic`] value; the variable of the request is not read.
fn alg(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_algebraic_term(&term, context), name, 0)?;
    Ok(Settled::Value(Answer::RealAlgebraic(value)))
}

/// `alg-root`: selects the 0-based ascending distinct real root `index` of the
/// input polynomial in `request.variable`, or of a stored list of real roots.
fn alg_root(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (ring, input, roles) = read_roots::<RealRoots>(name, table, request, context)?;
    let index = read_required_algebraic_integer(
        name,
        table,
        &roles,
        0,
        false,
        "alg-root index must be a nonnegative integer",
        context,
    )?;
    let value = match input {
        Input::Stored(roots) => roots.number(&ring, index, context),
        Input::Written(polynomial) => RealAlgebraic::from_root(&polynomial, index, context),
    };
    let value = operands::in_operand(value, name, 0)?;
    Ok(Settled::Value(Answer::RealAlgebraic(value)))
}

/// `radical`: computes the real-branch `degree`-th root of a closed real
/// algebraic expression; the variable of the request is not read.
fn radical(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let operands = operands::read(name, table, request, context)?;
    let value = operands::in_operand(
        real_roots::evaluate_algebraic_term(&operands.input, context),
        name,
        0,
    )?;
    let degree = read_required_algebraic_integer(
        name,
        table,
        &operands.roles,
        0,
        true,
        "radical degree must be a positive integer",
        context,
    )?;
    let root = operands::in_operand(value.nth_root(degree, context), name, 0)?;
    Ok(Settled::Value(Answer::RealAlgebraic(root)))
}

/// `alg-compare`: compares two closed real algebraic expressions (`input` and
/// `right`) and returns `-1`, `0`, or `1` as a canonical [`Term`]; the
/// variable of the request is not read.
fn alg_compare(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let operands = operands::read(name, table, request, context)?;
    let (Some(role_entries), Some(role_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table for alg-compare",
        )
        .into());
    };
    let (Some(entry), Some(right_term)) = (role_entries.first(), role_terms.first()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required right operand for alg-compare",
        )
        .into());
    };
    let left = operands::in_operand(
        real_roots::evaluate_algebraic_term(&operands.input, context),
        name,
        0,
    )?;
    let right = operands::in_operand(
        real_roots::evaluate_algebraic_term(right_term, context),
        name,
        entry.index,
    )?;
    let ordering = operands::in_operand(left.compare(&right, context), name, 0)?;
    let code = match ordering {
        Ordering::Less => -1_i64,
        Ordering::Equal => 0_i64,
        Ordering::Greater => 1_i64,
    };
    let term = operands::in_operand(Term::number(Rational::from(code), context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `minpoly`: returns the monic irreducible minimal polynomial of a closed
/// real algebraic expression in `request.variable` as a canonical [`Term`].
fn minpoly(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_algebraic_term(&term, context), name, 0)?;
    let poly = operands::in_operand(value.minimal_polynomial(&ring, context), name, 0)?;
    let result = operands::in_operand(ring.to_term(&poly, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(result)))
}

/// `alg-at`: evaluates a univariate rational function in `request.variable` at
/// a closed real algebraic `point`, attaching the nested
/// `algebraic-evaluation` cause frame on evaluation errors.
fn alg_at(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let operands = operands::read(name, table, request, context)?;
    let (Some(role_entries), Some(role_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(FaultKind::Internal, None, "missing role table for alg-at").into());
    };
    let (Some(point_entry), Some(point_term)) = (role_entries.first(), role_terms.first()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required point operand for alg-at",
        )
        .into());
    };
    let function = operands::in_operand(
        algebra::RationalFunction::from_term(&ring, &operands.input, context),
        name,
        0,
    )?;
    let point = operands::in_operand(
        real_roots::evaluate_algebraic_term(point_term, context),
        name,
        point_entry.index,
    )?;
    match real_roots::evaluate_rational_function(&function, &point, context) {
        Ok(value) => Ok(Settled::Value(Answer::RealAlgebraic(value))),
        Err(error) => {
            let nested = error.with_outer_frame(CauseFrame::new(CATEGORY_NAMES[0], 0));
            Err(operands::at_operand(nested.into(), name, 0))
        }
    }
}

/// `f-subs`: builds a `FunctionValue` from the input and optional
/// `scope` operand, parses zero or more `binding` (`name = expr`) operands via
/// the shared binding parser, and applies `FunctionValue::substitute`, whose
/// condition also says where a bound value has no value; `variable` is ignored.
fn f_subs(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let function =
        operands::in_operand(FunctionText::read(table, &request.input, context), name, 0)?;
    let written = read_optional_scope(name, table, 0, context)?;
    let Some(binding_entries) = table.roles.get(1) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for binding",
        )
        .into());
    };
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut bindings = Vec::with_capacity(binding_entries.len());
    for &entry in binding_entries {
        bindings.push(parse_function_binding(
            name, table, entry, &mut seen, context,
        )?);
    }
    let scope = merge_session_scope(name, table, written, context)?;
    let value = operands::in_operand(function.build(table, scope, context), name, 0)?;
    if bindings.is_empty() {
        return Ok(Settled::Value(Answer::FunctionValue(value)));
    }
    // The assumptions of a stored value on a right side, or of the session with a call
    // there, are merged once more in `substitute`, which does not say at which operand
    // they contradict the scope.
    let mut rights = bindings.iter().map(|(_, right)| right.assumptions());
    if rights.any(|facts| !facts.is_empty()) {
        let replaced = bindings.iter().map(|(name, _)| name.clone()).collect();
        let kept = value.assumptions().without(&replaced, context);
        let mut kept = operands::in_operand(kept, name, 0)?;
        for ((_, right), entry) in bindings.iter().zip(binding_entries) {
            let merged = kept.merge(right.assumptions(), context);
            kept = operands::in_operand(merged, name, entry.index)?;
        }
    }
    let substituted = operands::in_operand(value.substitute(&bindings, context), name, 0)?;
    Ok(Settled::Value(Answer::FunctionValue(substituted)))
}

/// `subs`: simultaneously substitutes one or more `binding` (`name = expr`)
/// operands into the canonical [`Term`] of the input via [`substitute_term`],
/// which simplifies no condition and does not report where a bound value has no
/// value; `variable` is ignored.
fn subs(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let term = operands::in_operand(operands::read_term(table, &request.input, context), name, 0)?;
    let Some(binding_entries) = table.roles.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for binding",
        )
        .into());
    };
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut bindings = Vec::with_capacity(binding_entries.len());
    for &entry in binding_entries {
        bindings.push(parse_term_binding(name, table, entry, &mut seen, context)?);
    }
    let substituted = operands::in_operand(substitute_term(&term, &bindings, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(substituted)))
}

/// `at`: constructs a univariate [`algebra::RationalFunction`] in
/// `request.variable` from the input, checks its preserved domain conditions
/// before evaluating at the required rational `point` operand, and returns the
/// exact rational value as [`Answer::Term`].
fn at(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let operands = operands::read(name, table, request, context)?;
    let (Some(point_entries), Some(point_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(FaultKind::Internal, None, "missing role table for point").into());
    };
    let (Some(point_entry), Some(point_term)) = (point_entries.first(), point_terms.first()) else {
        return Err(Error::new(FaultKind::Internal, None, "missing required point operand").into());
    };
    let rational = operands::in_operand(
        algebra::RationalFunction::from_term(&ring, &operands.input, context),
        name,
        0,
    )?;
    let point = extract_rational_point(name, point_entry.index, point_term, context)?;
    let value = operands::in_operand(rational.evaluate(&point, context), name, 0)?;
    let term = operands::in_operand(Term::number(value, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `complex`: evaluates a closed complex algebraic expression to its canonical
/// [`ComplexAlgebraic`] value; the variable of the request is not read.
fn complex(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_complex_term(&term, context), name, 0)?;
    Ok(Settled::Value(Answer::ComplexAlgebraic(value)))
}

/// `complex-roots`: isolates all distinct complex roots of the input
/// polynomial in `request.variable` with exact multiplicities, or returns the
/// stored list of them that the input names.
fn complex_roots(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (ring, input, _) = read_roots::<ComplexRoots>(name, table, request, context)?;
    let isolated = match input {
        Input::Stored(roots) => copied(roots, roots.storage(), context),
        Input::Written(polynomial) => {
            real_roots::isolate_complex_roots(&ring, &polynomial, context)
        }
    };
    let isolated = operands::in_operand(isolated, name, 0)?;
    Ok(Settled::Value(Answer::ComplexRoots(isolated)))
}

/// `complex-root`: selects the 0-based `(Re, Im)` ascending distinct complex
/// root `index` of the input polynomial in `request.variable`, or of a stored
/// list of complex roots.
fn complex_root(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (_, input, roles) = read_roots::<ComplexRoots>(name, table, request, context)?;
    let index = read_required_algebraic_integer(
        name,
        table,
        &roles,
        0,
        false,
        "complex-root index must be a nonnegative integer",
        context,
    )?;
    let value = match input {
        Input::Stored(roots) => root_of(roots, index, context),
        Input::Written(polynomial) => ComplexAlgebraic::from_root(&polynomial, index, context),
    };
    let value = operands::in_operand(value, name, 0)?;
    Ok(Settled::Value(Answer::ComplexAlgebraic(value)))
}

/// A copy of the root `index` of `roots`, counted from 0 in their order;
/// `Fault(OutsideDomain)` when there is none.
fn root_of(roots: &ComplexRoots, index: u64, context: &mut Context) -> Result<ComplexAlgebraic> {
    let position = usize::try_from(index).ok();
    match position.and_then(|position| roots.roots().get(position)) {
        Some(root) => copied(root.value(), root.value().storage(), context),
        None => Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "complex root index is out of range for the polynomial",
        )),
    }
}

/// `conjugate`: returns the complex conjugate of a closed complex algebraic
/// expression; the variable of the request is not read.
fn conjugate(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_complex_term(&term, context), name, 0)?;
    let conj = operands::in_operand(value.conjugate(context), name, 0)?;
    Ok(Settled::Value(Answer::ComplexAlgebraic(conj)))
}

/// `norm2`: returns the squared modulus of a closed complex algebraic
/// expression as a canonical [`RealAlgebraic`]; the variable is not read.
fn norm2(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_complex_term(&term, context), name, 0)?;
    let squared_norm = operands::in_operand(value.norm2(context), name, 0)?;
    Ok(Settled::Value(Answer::RealAlgebraic(squared_norm)))
}

/// `principal-root`: computes the principal `degree`-th root (`Arg in (-pi, pi]`)
/// of a closed complex algebraic expression; the variable is not read.
fn principal_root(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let operands = operands::read(name, table, request, context)?;
    let value = operands::in_operand(
        real_roots::evaluate_complex_term(&operands.input, context),
        name,
        0,
    )?;
    let degree = read_required_algebraic_integer(
        name,
        table,
        &operands.roles,
        0,
        true,
        "principal-root degree must be a positive integer",
        context,
    )?;
    let root = operands::in_operand(value.principal_root(degree, context), name, 0)?;
    Ok(Settled::Value(Answer::ComplexAlgebraic(root)))
}

/// `complex-minpoly`: returns the monic irreducible minimal polynomial of a
/// closed complex algebraic expression in `request.variable` as a [`Term`].
fn complex_minpoly(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_complex_term(&term, context), name, 0)?;
    let poly = operands::in_operand(value.minimal_polynomial(&ring, context), name, 0)?;
    let result = operands::in_operand(ring.to_term(&poly, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(result)))
}

/// `complex-at`: evaluates a univariate rational function in `request.variable`
/// at a closed complex algebraic `point`, preserving excluded-domain checks
/// and carrying only the entry cause frame (no nested category).
fn complex_at(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let operands = operands::read(name, table, request, context)?;
    let (Some(role_entries), Some(role_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table for complex-at",
        )
        .into());
    };
    let (Some(point_entry), Some(point_term)) = (role_entries.first(), role_terms.first()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required point operand for complex-at",
        )
        .into());
    };
    let function = operands::in_operand(
        algebra::RationalFunction::from_term(&ring, &operands.input, context),
        name,
        0,
    )?;
    let point = operands::in_operand(
        real_roots::evaluate_complex_term(point_term, context),
        name,
        point_entry.index,
    )?;
    let value = operands::in_operand(
        real_roots::evaluate_complex_rational_function(&function, &point, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::ComplexAlgebraic(value)))
}

/// `complex-equal`: tests exact structural equality of two closed complex
/// algebraic expressions (`input` and `right`), returning [`Answer::Query`]
/// carrying [`Truth`] and [`Evidence`]; the variable is not read.
fn complex_equal(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let operands = operands::read(name, table, request, context)?;
    let (Some(role_entries), Some(role_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table for complex-equal",
        )
        .into());
    };
    let (Some(entry), Some(right_term)) = (role_entries.first(), role_terms.first()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required right operand for complex-equal",
        )
        .into());
    };
    let left = operands::in_operand(
        real_roots::evaluate_complex_term(&operands.input, context),
        name,
        0,
    )?;
    let right = operands::in_operand(
        real_roots::evaluate_complex_term(right_term, context),
        name,
        entry.index,
    )?;
    let evidence = operands::in_operand(left.equals(&right, context), name, 0)?;
    let truth = match evidence {
        Evidence::Proved => Truth::True,
        Evidence::Refuted => Truth::False,
        _ => {
            return Err(operands::at_operand(
                Error::new(
                    FaultKind::Internal,
                    None,
                    "complex-equal produced non-decisive evidence",
                )
                .into(),
                name,
                0,
            ));
        }
    };
    let answer = operands::in_operand(
        QueryAnswer::new(truth, evidence, None, Assumptions::new()),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::Query(answer)))
}

/// `complex-real`: returns the real part of a closed complex algebraic
/// expression as a canonical [`RealAlgebraic`]; the variable is not read.
fn complex_real(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_complex_term(&term, context), name, 0)?;
    let re = operands::in_operand(value.real_part(context), name, 0)?;
    Ok(Settled::Value(Answer::RealAlgebraic(re)))
}

/// `complex-imag`: returns the imaginary part of a closed complex algebraic
/// expression as a canonical [`RealAlgebraic`]; the variable is not read.
fn complex_imag(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let term = operands::read(name, table, request, context)?.input;
    let value = operands::in_operand(real_roots::evaluate_complex_term(&term, context), name, 0)?;
    let im = operands::in_operand(value.imag_part(context), name, 0)?;
    Ok(Settled::Value(Answer::RealAlgebraic(im)))
}

/// `ineq`: solves a univariate real inequality or boolean condition in
/// `request.variable`, returning [`Answer::RealRelation`].
fn ineq(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    operands::start(name, table, request, context)?;
    let condition = operands::in_operand(
        operands::read_condition(table, &request.input, context),
        name,
        0,
    )?;
    let relation = operands::in_operand(
        real_sets::solve_condition(&condition, ring.variable(), context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::RealRelation(relation)))
}

/// `interval`: reads a single real interval in `set_input` syntax and returns
/// its canonical [`RealSet`](crate::real_sets::RealSet); disconnected unions
/// of two or more intervals fail with `Fault(InvalidInterval)`. The variable
/// of the request is not read.
fn interval(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let set = operands::in_operand(read_set(table, &request.input, context), name, 0)?;
    if set.intervals().len() > 1 {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidInterval,
                None,
                "interval requires a single interval, not a disconnected union",
            )
            .into(),
            name,
            0,
        ));
    }
    Ok(Settled::Value(Answer::RealSet(set)))
}

/// `set`: reads a real set in `set_input` syntax and returns its canonical
/// [`RealSet`](crate::real_sets::RealSet); the variable is not read.
fn set(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let set = operands::in_operand(read_set(table, &request.input, context), name, 0)?;
    Ok(Settled::Value(Answer::RealSet(set)))
}

/// `set-union`: returns the canonical union of `input` and `right`; the
/// variable of the request is not read.
fn set_union(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (left, right) = read_binary_real_sets(name, table, request, context)?;
    let union = operands::in_operand(left.union(&right, context), name, 0)?;
    Ok(Settled::Value(Answer::RealSet(union)))
}

/// `set-intersect`: returns the canonical intersection of `input` and `right`;
/// the variable of the request is not read.
fn set_intersect(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (left, right) = read_binary_real_sets(name, table, request, context)?;
    let intersection = operands::in_operand(left.intersection(&right, context), name, 0)?;
    Ok(Settled::Value(Answer::RealSet(intersection)))
}

/// `set-difference`: returns the canonical set difference `input \ right`;
/// the variable of the request is not read.
fn set_difference(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (left, right) = read_binary_real_sets(name, table, request, context)?;
    let difference = operands::in_operand(left.difference(&right, context), name, 0)?;
    Ok(Settled::Value(Answer::RealSet(difference)))
}

/// `set-complement`: returns the canonical complement of `input` in
/// $\mathbb{R}$; the variable of the request is not read.
fn set_complement(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let set = operands::in_operand(read_set(table, &request.input, context), name, 0)?;
    let complement = operands::in_operand(set.complement(context), name, 0)?;
    Ok(Settled::Value(Answer::RealSet(complement)))
}

/// `contains`: tests exact membership of a closed real algebraic `point` in
/// the real set `input`, attaching the nested `membership` cause frame on
/// membership-step errors and returning [`Answer::Query`]; the variable is
/// not read.
fn contains(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let Some(role_entries) = table.roles.first() else {
        return Err(
            Error::new(FaultKind::Internal, None, "missing role table for contains").into(),
        );
    };
    let Some(point_entry) = role_entries.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required point operand for contains",
        )
        .into());
    };
    let set = operands::in_operand(read_set(table, &request.input, context), name, 0)?;
    let point_term = operands::read_entry(name, table, *point_entry, context)?;
    let point = operands::in_operand(
        real_roots::evaluate_algebraic_term(&point_term, context),
        name,
        point_entry.index,
    )?;
    let member = match set.contains(&point, context) {
        Ok(member) => member,
        Err(error) => {
            let nested = error.with_outer_frame(CauseFrame::new(CATEGORY_NAMES[2], 0));
            return Err(operands::at_operand(nested.into(), name, 0));
        }
    };
    let (truth, evidence) = if member {
        (Truth::True, Evidence::Proved)
    } else {
        (Truth::False, Evidence::Refuted)
    };
    let answer = operands::in_operand(
        QueryAnswer::new(truth, evidence, None, Assumptions::new()),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::Query(answer)))
}

/// `rel-and`: solves `input` and `right` as univariate relations in
/// `request.variable` (attaching the nested `ineq` cause frame on per-operand
/// relation failures) and returns their conjunction as [`Answer::RealRelation`].
fn rel_and(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    operands::start(name, table, request, context)?;
    let right_entry = required_right_entry(table, "rel-and")?;
    let left = eval_nested_ineq(name, table, 0, &request.input, ring.variable(), context)?;
    let right = eval_nested_ineq(
        name,
        table,
        right_entry.index,
        right_entry.text,
        ring.variable(),
        context,
    )?;
    let combined = operands::in_operand(left.and(&right, context), name, 0)?;
    Ok(Settled::Value(Answer::RealRelation(combined)))
}

/// `rel-or`: solves `input` and `right` as univariate relations in
/// `request.variable` (attaching the nested `ineq` cause frame on per-operand
/// relation failures) and returns their disjunction as [`Answer::RealRelation`].
fn rel_or(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    operands::start(name, table, request, context)?;
    let right_entry = required_right_entry(table, "rel-or")?;
    let left = eval_nested_ineq(name, table, 0, &request.input, ring.variable(), context)?;
    let right = eval_nested_ineq(
        name,
        table,
        right_entry.index,
        right_entry.text,
        ring.variable(),
        context,
    )?;
    let combined = operands::in_operand(left.or(&right, context), name, 0)?;
    Ok(Settled::Value(Answer::RealRelation(combined)))
}

/// `rel-not`: solves `input` as a univariate relation in `request.variable`
/// (attaching the nested `ineq` cause frame on relation failures) and returns
/// its domain-preserving negation as [`Answer::RealRelation`].
fn rel_not(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    operands::start(name, table, request, context)?;
    let relation = eval_nested_ineq(name, table, 0, &request.input, ring.variable(), context)?;
    let negated = operands::in_operand(relation.not(context), name, 0)?;
    Ok(Settled::Value(Answer::RealRelation(negated)))
}

/// `number-field`: validates `request.variable`, expands `input` as a
/// univariate polynomial over $\mathbb{Q}$ in that variable, evaluates the
/// required `embedding` operand to a complex algebraic root, certifies
/// irreducibility and resolves its canonical complex embedding index,
/// returning [`Answer::NumberField`].
fn number_field(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = ring(&request.variable, context)?;
    let operands = operands::read(name, table, request, context)?;
    let (Some(role_entries), Some(role_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table for number-field",
        )
        .into());
    };
    let (Some(embedding_entry), Some(embedding_term)) = (role_entries.first(), role_terms.first())
    else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required embedding operand for number-field",
        )
        .into());
    };
    let polynomial = operands::in_operand(ring.expand(&operands.input, context), name, 0)?;
    let embedding = operands::in_operand(
        real_roots::evaluate_complex_term(embedding_term, context),
        name,
        embedding_entry.index,
    )?;
    let field = operands::in_operand(
        real_roots::number_field_from_embedding(&polynomial, &embedding, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::NumberField(field)))
}

/// `field-element`: reads `input` (in generator `a`) and required `field`
/// (`field_input`) and returns the canonical reduced [`Answer::FieldElement`];
/// `request.variable` is not read.
fn field_element(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (element, _) = read_field_element_operands(name, table, request, context)?;
    Ok(Settled::Value(Answer::FieldElement(element)))
}

/// `field-value`: reads `input` (in generator `a`) and required `field`
/// (`field_input`), reduces `input` in the field, and evaluates it under the
/// field's complex embedding inside the nested `complex-embedding` frame at
/// the `field` operand's index, returning [`Answer::ComplexAlgebraic`];
/// `request.variable` is not read.
fn field_value(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let (element, field_index) = read_field_element_operands(name, table, request, context)?;
    match element.to_complex(context) {
        Ok(value) => Ok(Settled::Value(Answer::ComplexAlgebraic(value))),
        Err(error) => {
            let nested = error.with_outer_frame(CauseFrame::new(CATEGORY_NAMES[1], field_index));
            Err(operands::at_operand(nested.into(), name, 0))
        }
    }
}

/// Shared operand reading and reduction helper for `field-element` and
/// `field-value`: checks total input bytes, parses `input` (`input`) and
/// required `field` (`field_input`) in signature order, and reduces `input` in
/// the field via [`FieldElement::from_term`]. Each of the two may name a stored
/// value instead, and a stored element must belong to the field.
fn read_field_element_operands(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<(FieldElement, u64)> {
    operands::start(name, table, request, context)?;
    let Some(role_entries) = table.roles.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table for field operation",
        ));
    };
    let Some(field_entry) = role_entries.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required field operand",
        ));
    };
    let text = request.input.as_str();
    let stored = stored::stored_element(table, text, context);
    let input = match operands::in_operand(stored, name, 0)? {
        Some(element) => Input::Stored(element),
        None => {
            let term = operands::read_unbound_term(text, context);
            Input::Written(operands::in_operand(term, name, 0)?)
        }
    };
    let field = operands::in_operand(
        read_field(table, field_entry.text, context),
        name,
        field_entry.index,
    )?;
    let element = match input {
        Input::Stored(element) => {
            require_same_parent(element.field(), &field, context).map(|()| element)
        }
        Input::Written(term) => FieldElement::from_term(field, &term, context),
    };
    Ok((operands::in_operand(element, name, 0)?, field_entry.index))
}

/// The number field that `text` names in the session of `table`, or that it
/// writes.
fn read_field(table: &Table<'_>, text: &str, context: &mut Context) -> Result<NumberField> {
    match stored::stored_copy(table, text, context)? {
        Some(field) => Ok(field),
        None => operands::read_field(text, context),
    }
}

/// Reads the required `right` operand entry from a binary table.
fn required_right_entry<'a>(table: &Table<'a>, operation: &'static str) -> Result<Entry<'a>> {
    let Some(role_entries) = table.roles.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            match operation {
                "rel-and" => "missing role table for rel-and",
                "rel-or" => "missing role table for rel-or",
                _ => "missing role table for binary real-set operation",
            },
        ));
    };
    let Some(entry) = role_entries.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            match operation {
                "rel-and" => "missing required right operand for rel-and",
                "rel-or" => "missing required right operand for rel-or",
                _ => "missing required right operand for binary real-set operation",
            },
        ));
    };
    Ok(*entry)
}

/// The real set that `text` names in the session of `table`, or that it writes.
fn read_set(table: &Table<'_>, text: &str, context: &mut Context) -> Result<RealSet> {
    match stored::stored_set(table, text, context)? {
        Some(set) => Ok(set),
        None => operands::read_set(text, context),
    }
}

/// Reads `input` and the required `right` operand as canonical [`RealSet`]s.
fn read_binary_real_sets(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<(crate::real_sets::RealSet, crate::real_sets::RealSet)> {
    operands::start(name, table, request, context)?;
    let right_entry = required_right_entry(table, name)?;
    let left = operands::in_operand(read_set(table, &request.input, context), name, 0)?;
    let right = operands::in_operand(
        read_set(table, right_entry.text, context),
        name,
        right_entry.index,
    )?;
    Ok((left, right))
}

/// Evaluates one relation operand through the nested `ineq` sub-step, attaching
/// `[CauseFrame::new(name, operand_index), CauseFrame::new("ineq", 0)]` on any
/// error.
fn eval_nested_ineq(
    name: &'static str,
    table: &Table<'_>,
    operand_index: u64,
    text: &str,
    variable: &str,
    context: &mut Context,
) -> Reading<RealRelation> {
    match run_ineq_step(table, text, variable, context) {
        Ok(relation) => Ok(relation),
        Err(error) => {
            let nested = operands::at_operand(error, "ineq", 0);
            Err(operands::at_operand(nested, name, operand_index))
        }
    }
}

/// Parses and solves a single univariate real condition for [`eval_nested_ineq`],
/// or takes the stored relation that the text names.
fn run_ineq_step(
    table: &Table<'_>,
    text: &str,
    variable: &str,
    context: &mut Context,
) -> Reading<RealRelation> {
    if let Some(relation) = stored::stored_relation(table, text, variable, context)? {
        return Ok(relation);
    }
    let condition = operands::read_condition(table, text, context)?;
    Ok(real_sets::solve_condition(&condition, variable, context)?)
}

/// Extracts an exact rational point from a parsed [`Term`]: free symbols fail
/// with `Fault(UnknownSymbol)` and closed non-rational terms (such as `pi` or
/// `sqrt(2)`) fail with `Fault(NotPolynomial)`, carrying the operand's cause
/// frame.
fn extract_rational_point(
    name: &'static str,
    index: u64,
    term: &Term,
    context: &mut Context,
) -> Result<Rational> {
    if let Some(number) = term.as_number() {
        return Ok(number.clone());
    }
    if operands::in_operand(term.has_free_symbol(context), name, index)? {
        Err(operands::at_operand(
            Error::new(
                FaultKind::UnknownSymbol,
                None,
                "evaluation point must be a rational number, and it holds a free symbol",
            ),
            name,
            index,
        ))
    } else {
        Err(operands::at_operand(
            Error::new(
                FaultKind::NotPolynomial,
                None,
                "evaluation point must be an exact rational number",
            ),
            name,
            index,
        ))
    }
}

/// Reads a required nonnegative (or strictly positive when `require_positive`
/// is true) exact integer role operand at `role_index`, bounded against
/// `LimitField::Exponent`; any other value fails with `message`.
fn read_required_algebraic_integer(
    name: &'static str,
    table: &Table<'_>,
    roles: &[Vec<Term>],
    role_index: usize,
    require_positive: bool,
    message: &'static str,
    context: &mut Context,
) -> Result<u64> {
    let (Some(entries), Some(terms)) = (table.roles.get(role_index), roles.get(role_index)) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for algebraic integer operand",
        ));
    };
    let (Some(entry), Some(term)) = (entries.first(), terms.first()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required algebraic integer operand",
        ));
    };
    let Some(rat) = term.as_number() else {
        return Err(operands::at_operand(
            Error::new(FaultKind::OutsideDomain, None, message),
            name,
            entry.index,
        ));
    };
    let valid_sign = if require_positive {
        rat.is_positive()
    } else {
        !rat.is_negative()
    };
    if !rat.is_integer() || !valid_sign {
        return Err(operands::at_operand(
            Error::new(FaultKind::OutsideDomain, None, message),
            name,
            entry.index,
        ));
    }
    let value_opt = rat.numerator().magnitude_u64();
    operands::in_operand(
        context.check_width_at(LimitField::Exponent, i64::MAX as u64, value_opt, None),
        name,
        entry.index,
    )?;
    match value_opt {
        Some(value) => Ok(value),
        None => Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "admitted algebraic integer operand did not fit in u64",
            ),
            name,
            entry.index,
        )),
    }
}

/// Reads a required `center` role operand at `role_index`, parsing it with the
/// `input` start symbol and requiring a closed term without free symbols.
fn read_required_center(
    name: &'static str,
    table: &Table<'_>,
    role_index: usize,
    context: &mut Context,
) -> Reading<Term> {
    let Some(entries) = table.roles.get(role_index) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for required center",
        )
        .into());
    };
    let Some(entry) = entries.first() else {
        return Err(
            Error::new(FaultKind::Internal, None, "missing required center operand").into(),
        );
    };
    let center = operands::read_entry(name, table, *entry, context)?;
    if operands::in_operand(center.has_free_symbol(context), name, entry.index)? {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::UnknownSymbol,
                None,
                "f-series center must be a closed term without free symbols",
            )
            .into(),
            name,
            entry.index,
        ));
    }
    Ok(center)
}

/// Reads a required `order` role operand at `role_index`, parsing it as a
/// canonical [`Term`] and requiring a nonnegative exact integer within
/// `LimitField::Exponent` and [`crate::functions::MAX_SERIES_POWER`].
fn read_required_series_order(
    name: &'static str,
    table: &Table<'_>,
    role_index: usize,
    context: &mut Context,
) -> Reading<u64> {
    let Some(entries) = table.roles.get(role_index) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for required order",
        )
        .into());
    };
    let Some(entry) = entries.first() else {
        return Err(Error::new(FaultKind::Internal, None, "missing required order operand").into());
    };
    let term = operands::read_entry(name, table, *entry, context)?;
    let Some(rat) = term.as_number() else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::OutsideDomain,
                None,
                "f-series order must be a nonnegative integer",
            )
            .into(),
            name,
            entry.index,
        ));
    };
    if !rat.is_integer() || rat.is_negative() {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::OutsideDomain,
                None,
                "f-series order must be a nonnegative integer",
            )
            .into(),
            name,
            entry.index,
        ));
    }
    let order_opt = rat.numerator().magnitude_u64();
    operands::in_operand(
        context.check_width_at(
            LimitField::Exponent,
            crate::functions::MAX_SERIES_POWER,
            order_opt,
            None,
        ),
        name,
        entry.index,
    )?;
    match order_opt {
        Some(order) => Ok(order),
        None => Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "admitted f-series order did not fit in u64",
            )
            .into(),
            name,
            entry.index,
        )),
    }
}

/// Reads an optional `order` role operand at `role_index`, defaulting to `1`
/// when omitted. When present, parses the operand as a canonical [`Term`] and
/// requires a nonnegative exact integer within `LimitField::Exponent`.
fn read_optional_order(
    name: &'static str,
    table: &Table<'_>,
    role_index: usize,
    context: &mut Context,
) -> Reading<u64> {
    let Some(entries) = table.roles.get(role_index) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for optional order",
        )
        .into());
    };
    let Some(entry) = entries.first() else {
        return Ok(1);
    };
    let term = operands::read_entry(name, table, *entry, context)?;
    let Some(rat) = term.as_number() else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::OutsideDomain,
                None,
                "f-diff order must be a nonnegative integer",
            )
            .into(),
            name,
            entry.index,
        ));
    };
    if !rat.is_integer() || rat.is_negative() {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::OutsideDomain,
                None,
                "f-diff order must be a nonnegative integer",
            )
            .into(),
            name,
            entry.index,
        ));
    }
    let order_opt = rat.numerator().magnitude_u64();
    operands::in_operand(
        context.check_bound_at(LimitField::Exponent, order_opt, None),
        name,
        entry.index,
    )?;
    match order_opt {
        Some(order) => Ok(order),
        None => Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "admitted f-diff order did not fit in u64",
            )
            .into(),
            name,
            entry.index,
        )),
    }
}

/// Reads an optional `scope` role operand at `role_index`, defaulting to the
/// empty [`Assumptions`] scope when omitted. The operand index of the entry, 0
/// without one, comes with it for the errors of [`merge_session_scope`].
fn read_optional_scope(
    name: &'static str,
    table: &Table<'_>,
    role_index: usize,
    context: &mut Context,
) -> Result<(Assumptions, u64)> {
    match table.roles.get(role_index) {
        Some(entries) => match entries.first() {
            Some(entry) => {
                let scope = operands::read_scope(table, entry.text, context);
                Ok((operands::in_operand(scope, name, entry.index)?, entry.index))
            }
            None => Ok((Assumptions::new(), 0)),
        },
        None => Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for optional scope",
        )),
    }
}

/// The first part of step 8 of an operation that computes under a scope: what
/// its session assumes, merged with the scope that [`read_optional_scope`] read at
/// the operand `index`, which the errors name.
fn merge_session_scope(
    name: &'static str,
    table: &Table<'_>,
    (written, index): (Assumptions, u64),
    context: &mut Context,
) -> Result<Assumptions> {
    let scope = operands::with_session_scope(table, written, context);
    operands::in_operand(scope, name, index)
}

/// Reads a required `property` role operand at `role_index`.
fn read_required_property(
    name: &'static str,
    table: &Table<'_>,
    role_index: usize,
    context: &mut Context,
) -> Result<Property> {
    let Some(entries) = table.roles.get(role_index) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for required property",
        ));
    };
    let Some(entry) = entries.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required property operand",
        ));
    };
    parse_property_operand(name, *entry, context)
}

/// Parses one `property` operand entry by charging `entry.text.len() + 1` work
/// units, trimming ASCII whitespace, and parsing the exact keyword via
/// [`Property::from_str`].
fn parse_property_operand(
    name: &'static str,
    entry: Entry<'_>,
    context: &mut Context,
) -> Result<Property> {
    let charge = (entry.text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, entry.index)?;
    let bytes = entry.text.as_bytes();
    let mut start = 0;
    while start < bytes.len() && bytes[start].is_ascii_whitespace() {
        start += 1;
    }
    let (start, end) = if start == bytes.len() {
        (bytes.len(), bytes.len())
    } else {
        let mut end = bytes.len();
        while end > start && bytes[end - 1].is_ascii_whitespace() {
            end -= 1;
        }
        (start, end)
    };
    let Some(trimmed) = entry.text.get(start..end) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while trimming assumption property",
            ),
            name,
            entry.index,
        ));
    };
    match trimmed.parse::<Property>() {
        Ok(property) => Ok(property),
        Err(_) => Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "unknown assumption property: expected complex, real, integer, positive, negative, nonnegative, nonpositive, zero or nonzero",
            ),
            name,
            entry.index,
        )),
    }
}

/// Reads an optional number role operand at `role_index`, returning `None`
/// when omitted or `Fault(UnknownSymbol)` at the entry's operand index when
/// the parsed term is not a number, as [`extract_number`] states.
fn read_optional_number(
    name: &'static str,
    table: &Table<'_>,
    roles: &[Vec<Term>],
    role_index: usize,
) -> Result<Option<Rational>> {
    let (Some(entries), Some(terms)) = (table.roles.get(role_index), roles.get(role_index)) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for optional number",
        ));
    };
    match (entries.first(), terms.first()) {
        (None, None) => Ok(None),
        (Some(entry), Some(term)) => extract_number(name, entry.index, term).map(Some),
        _ => Err(Error::new(
            FaultKind::Internal,
            None,
            "role table length mismatch for optional number",
        )),
    }
}

/// Reads a required number role operand at `role_index`, returning
/// `Fault(UnknownSymbol)` at the entry's operand index when the parsed term
/// is not a number, as [`extract_number`] states.
fn read_required_number(
    name: &'static str,
    table: &Table<'_>,
    roles: &[Vec<Term>],
    role_index: usize,
) -> Result<Rational> {
    let (Some(entries), Some(terms)) = (table.roles.get(role_index), roles.get(role_index)) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table entry for required number",
        ));
    };
    let (Some(entry), Some(term)) = (entries.first(), terms.first()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing required number operand",
        ));
    };
    extract_number(name, entry.index, term)
}

/// Extracts a rational number from a parsed `Term`, reporting
/// `Fault(UnknownSymbol)` with the operand's cause frame if the term is not a
/// number: if it holds a symbol, or is a closed term that does not reduce to a
/// number, such as `pi`, `sqrt(2)` or `cos(pi/3)`.
pub(super) fn extract_number(name: &'static str, index: u64, term: &Term) -> Result<Rational> {
    operands::in_operand(number_of(term), name, index)
}

/// As [`extract_number`], for an operand without a cause frame.
pub(super) fn number_of(term: &Term) -> Result<Rational> {
    match term.as_number() {
        Some(number) => Ok(number.clone()),
        None => Err(Error::new(
            FaultKind::UnknownSymbol,
            None,
            "the operand needs a number, and it holds a symbol, which has no value",
        )),
    }
}

/// Validates the request variable, reads `input`, and expands it into a
/// polynomial in $\mathbb{Q}[x]$.
fn read_unary_polynomial(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<(PolynomialRing, Polynomial)> {
    let ring = ring(&request.variable, context)?;
    let term = operands::read(name, table, request, context)?.input;
    let polynomial = operands::in_operand(ring.expand(&term, context), name, 0)?;
    Ok((ring, polynomial))
}

/// An input that is either the value that a session binds to its whole text or
/// what the text writes.
enum Input<S, W> {
    /// What the stored value gives.
    Stored(S),
    /// What the text gives.
    Written(W),
}

/// Validates the request variable, then reads `input`, as the name of a stored
/// list of roots of the type `T` or as an expression, and the terms of the
/// roles. The list is read in place, and the polynomial is expanded once all
/// operands are read.
fn read_roots<'a, T: 'static>(
    name: &'static str,
    table: &Table<'a>,
    request: &Request,
    context: &mut Context,
) -> Reading<(PolynomialRing, Input<&'a T, Polynomial>, RoleTerms)> {
    let ring = ring(&request.variable, context)?;
    operands::start(name, table, request, context)?;
    let text = request.input.as_str();
    let stored = stored::stored_if(table, text, Value::downcast_atom::<T>, context);
    if let Some(roots) = operands::in_operand(stored, name, 0)? {
        let roles = stored::read_roles(name, table, context)?;
        return Ok((ring, Input::Stored(roots), roles));
    }
    let term = operands::in_operand(operands::read_term(table, text, context), name, 0)?;
    let roles = stored::read_roles(name, table, context)?;
    let polynomial = operands::in_operand(ring.expand(&term, context), name, 0)?;
    Ok((ring, Input::Written(polynomial), roles))
}

/// Validates the request variable, reads `input` and the single required role
/// operand, and expands both into polynomials in $\mathbb{Q}[x]$, attaching
/// each operand's own index on expansion errors.
fn read_binary_polynomials(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<(PolynomialRing, Polynomial, Polynomial)> {
    let ring = ring(&request.variable, context)?;
    let operands = operands::read(name, table, request, context)?;
    let (Some(role_entries), Some(role_terms)) = (table.roles.first(), operands.roles.first())
    else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "missing role table for binary operation",
        )
        .into());
    };
    let (Some(entry), Some(role_term)) = (role_entries.first(), role_terms.first()) else {
        return Err(Error::new(FaultKind::Internal, None, "missing required role operand").into());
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
pub(super) fn variable_error(error: Error) -> Error {
    match error.kind() {
        ErrorKind::Fault(FaultKind::Syntax) => Error::new(
            FaultKind::Syntax,
            None,
            "the variable is not a symbol name: a letter or `_` followed by letters, digits and `_`",
        ),
        ErrorKind::Fault(FaultKind::Unsupported) => Error::new(
            FaultKind::Unsupported,
            None,
            "the variable is a reserved name: pi, i and undefined cannot be used as variable names",
        ),
        ErrorKind::ResourceLimit
        | ErrorKind::Cancelled
        | ErrorKind::DeadlineExceeded
        | ErrorKind::Fault(_) => error,
    }
}
