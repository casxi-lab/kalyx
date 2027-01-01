//! kalyx, the computer algebra library of casξ.
//!
//! The library is being built from its foundations. So far it holds the
//! types of its errors and result states: [`Error`], with its [`ErrorKind`],
//! its [`CauseFrame`] records and the [`LimitExceeded`] record of a request
//! limit, and [`Settled`], which carries a value or a [`MathState`]; the
//! shared result types [`Evidence`], the evidence of a decision,
//! [`Truth`], a three-valued truth value, [`Completeness`], the
//! completeness of a result, and [`Guarantee`], the guarantee level of a
//! result; and the request [`Context`] with
//! its [`Limits`], which charges work, observes the deadline and
//! cancellation, bounds output and accounts for frames and temporaries. The
//! rest of the context is in the [`context`] module. The [`number`] module
//! holds the
//! exact integers and rationals, the [`coefficient`] module the
//! coefficient-field trait with the field of rationals and the prime fields,
//! and the [`term`]
//! module the term core: one immutable representation of numbers, symbols,
//! sums, products and integer powers, kept in canonical form. The [`syntax`]
//! module holds the one grammar of the library's input, and [`parse`] reads
//! an expression in it into a term. The [`polynomial`] module holds the
//! univariate polynomials over a coefficient ring, with the expansion of
//! terms into polynomials over $\mathbb{Q}$, the conversion back to terms and
//! differentiation. The [`multivariate`] module holds multivariate polynomial
//! rings over a coefficient ring and the monomial orders `lex`, `grlex`,
//! `grevlex` and block elimination orders. The [`algebra`] module holds exact univariate polynomial
//! algebra over $\mathbb{Q}$: multimodular GCD, subresultant resultant and
//! discriminant, polynomial composition, and Yun square-free factorization.
//! The [`real_roots`] module holds exact real root isolation, closed-interval
//! root counting, interval refinement, and mathematical root comparison over
//! $\mathbb{Q}[x]$.
//! The [`real_sets`] module holds canonical real interval sets, univariate
//! rational inequality solving, and boolean real-relation combinations over
//! $\mathbb{R}$.
//! The [`assumptions`] module holds explicit assumption scopes, symbol
//! properties, and iterative property inference over terms.
//! The [`functions`] module holds [`functions::FunctionValue`], pairing a
//! canonical term with its accumulated domain condition and explicit assumption
//! scope, together with [`functions::remove_negative_exponents`].
//! The [`binary64`] module holds the IEEE 754 binary64 scalar path: bit-pattern
//! operations, error-free transformations, outward-rounded directed arithmetic
//! and intervals, normalized double-double arithmetic, reproducible elementary
//! functions, and exact conversions with [`number::Rational`].
//! The [`numerical`] module holds exact dyadic rounding, precision settings,
//! certified real and complex enclosures, the evaluation target trait and
//! elementary kernel dispatch, and numerical result types.
//! The [`program`] module holds the compiled forms of user functions, programs
//! and calls, which the [`syntax`] module reads, and runs them for the operations
//! `program`, `fn` and `call` of the command entry.
//! The [`random`] module holds reproducible random streams: immutable streams
//! that a seed or a key determines and that can be forked.
//! The [`value`] module holds the extensible value-kind registry, reserved
//! future slots, closed five-ring erased univariate polynomials, unified
//! three-valued truth helpers, and cached-cost runtime values.
//! The [`encoding`] module holds the canonical bytes of a value:
//! [`encoding::encode_value`] writes them, [`encoding::decode_value`] reads
//! them, accepting no other bytes, and [`encoding::value_digest`] hashes them.
//! [`encoding::compute_cache_key`] gives the key under which a host can store
//! the result of a request.
//! The [`command`] module holds the command entry:
//! [`execute`] runs a [`Request`] under a context and returns its
//! [`Outcome`], and [`command::serialize`] writes an outcome as the line
//! bytes that are the only output format of the library.
//! The [`session`] module holds the session environment: named values that
//! requests bind and read under a version that every change advances.
//! The [`dependencies`] module extracts the direct session binding names read
//! by a compiled unit and encodes a [`dependencies::DependencySet`] in
//! canonical binary form.
//!
//! The public names of this crate root are listed in `api/root-names.txt`,
//! and a test fails when the two differ.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

// The library supports only 64-bit targets.
const _: () = assert!(usize::BITS == 64, "kalyx supports only 64-bit targets");

pub mod algebra;
pub mod assumptions;
pub mod binary64;
pub mod coefficient;
pub mod command;
pub mod context;
pub mod dependencies;
pub(crate) mod digest;
mod elimination;
pub mod encoding;
mod error;
pub mod functions;
pub mod multivariate;
pub mod number;
pub mod numerical;
pub mod polynomial;
pub mod program;
pub mod random;
pub mod real_roots;
pub mod real_sets;
mod registry;
pub mod session;
mod shared;
pub mod syntax;
pub mod term;
mod test_support;
pub mod value;

pub use command::{Outcome, Request, execute};
pub use context::{Context, Limits};
pub use error::{
    CauseFrame, Error, ErrorClass, ErrorKind, FaultKind, LimitAmount, LimitExceeded, LimitField,
    LimitId, LimitScope, MathState, Result, Settled, Span,
};
pub use shared::{Completeness, Evidence, Guarantee, Truth};
pub use syntax::parse;
