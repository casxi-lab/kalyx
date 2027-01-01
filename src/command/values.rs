//! The two conversions between the answer of a request and the value that a
//! session stores.
//!
//! One table names the payload and the value kind of each variant of
//! [`Answer`], and both conversions follow it. A term, the collection values,
//! an iterator, a user function and a program are reference-counted and share
//! their storage with the source without copying the payload, and a truth value
//! is copied directly.
//! The payload of every other kind is copied, and the nodes and bytes of its
//! cost are charged before the copy is made.

#[cfg(test)]
mod tests;

use crate::algebra::{
    Factorization, MultivariateDivision, MultivariateFactorization, PartialFractions,
    RationalFunction, SquarefreeDecomposition,
};
use crate::assumptions::Assumptions;
use crate::coefficient::{NumberField, Rationals};
use crate::context::{Storage, StorageCost};
use crate::functions::{FunctionValue, SeriesExpansion};
use crate::multivariate::MultivariateRing;
use crate::numerical::{Precision, RoundedReal};
use crate::random::RandomStream;
use crate::real_roots::{
    ComplexAlgebraic, ComplexRoots, FieldElement, RealAlgebraic, RealRoots, RootCount,
};
use crate::real_sets::{RealRelation, RealSet};
use crate::term::Term;
use crate::value::{AtomPayload, Binary64Value, ErasedPolynomial, Value, find_kind};
use crate::{Context, Error, Evidence, FaultKind, LimitScope, Result};

use super::{
    Answer, ComplexBallAnswer, DivremAnswer, GcdexAnswer, MultivariatePolynomialAnswer,
    QueryAnswer, RealBallAnswer,
};

/// Defines [`value_of`] and [`answer_of`] from the rows
/// `variant(payload) = kind` of the variants whose payload is copied.
macro_rules! conversions {
    ($($variant:ident($payload:ty) = $kind:literal,)+) => {
        /// The value that a session stores for `answer`, of the value kind of
        /// its variant.
        ///
        /// # Errors
        ///
        /// `ResourceLimit` when the value does not fit the storage limits or its
        /// charge does not fit the work, both before anything is copied; and
        /// `Cancelled` or `DeadlineExceeded` on interruption.
        pub(crate) fn value_of(answer: &Answer, context: &mut Context) -> Result<Value> {
            match answer {
                Answer::Term(term) => Value::from_term(term.clone(), context),
                Answer::Truth(truth) => Value::from_truth(*truth, context),
                Answer::Text(value)
                | Answer::List(value)
                | Answer::Tuple(value)
                | Answer::Record(value)
                | Answer::Map(value)
                | Answer::Iterator(value)
                | Answer::UserFunction(value)
                | Answer::Program(value) => value.clone_checked(context),
                $(Answer::$variant(payload) => stored($kind, payload, context),)+
            }
        }

        /// The answer that holds `value`. A value of one of the kinds of a single
        /// term shape, which only a decoded encoding has, gives the term that it
        /// holds, so storing that answer again gives a value of the kind `term`.
        ///
        /// # Errors
        ///
        /// As [`value_of`], and `Fault(Unsupported)` for a value of a kind that a
        /// caller has registered, which no answer has. No operand and no encoding
        /// gives one, but a caller can put it into an iterator with a function.
        pub(crate) fn answer_of(value: Value, context: &mut Context) -> Result<Answer> {
            // The kind `term` and the kinds of a single term shape.
            if let Some(term) = value.downcast_atom::<Term>() {
                return Ok(Answer::Term(term.clone()));
            }
            if let Some(truth) = value.as_truth() {
                return Ok(Answer::Truth(truth));
            }
            if value.as_text().is_some() {
                return Ok(Answer::Text(value));
            }
            if value.as_list().is_some() {
                return Ok(Answer::List(value));
            }
            if value.as_tuple().is_some() {
                return Ok(Answer::Tuple(value));
            }
            if value.as_record().is_some() {
                return Ok(Answer::Record(value));
            }
            if value.as_map().is_some() {
                return Ok(Answer::Map(value));
            }
            if value.as_iterator().is_some() {
                return Ok(Answer::Iterator(value));
            }
            if value.as_user_function().is_some() {
                return Ok(Answer::UserFunction(value));
            }
            if value.as_program().is_some() {
                return Ok(Answer::Program(value));
            }
            match value.kind_name() {
                $($kind => match value.downcast_atom::<$payload>() {
                    Some(payload) => {
                        Ok(Answer::$variant(copied(payload, value.storage(), context)?))
                    }
                    None => Err(no_answer()),
                },)+
                _ => Err(Error::new(
                    FaultKind::Unsupported,
                    None,
                    "no operation gives a value of an extension kind",
                )),
            }
        }
    };
}

conversions! {
    Divrem(DivremAnswer) = "divrem",
    Gcdex(GcdexAnswer) = "gcdex",
    Squarefree(SquarefreeDecomposition) = "squarefree",
    Roots(RealRoots) = "roots",
    RootCount(RootCount) = "root-count",
    FunctionValue(FunctionValue) = "function-value",
    Factorization(Factorization) = "factorization",
    PartialFractions(PartialFractions) = "partial-fractions",
    RationalFunction(RationalFunction) = "rational-function",
    Query(QueryAnswer) = "query",
    MultivariateRing(MultivariateRing<Rationals>) = "multivariate-ring",
    MultivariatePolynomial(MultivariatePolynomialAnswer) = "multivariate-polynomial",
    MultivariateDivision(MultivariateDivision) = "multivariate-division",
    MultivariateFactorization(MultivariateFactorization) = "multivariate-factorization",
    Series(SeriesExpansion) = "series",
    RealAlgebraic(RealAlgebraic) = "real-algebraic",
    ComplexAlgebraic(ComplexAlgebraic) = "complex-algebraic",
    ComplexRoots(ComplexRoots) = "complex-roots",
    RealSet(RealSet) = "real-set",
    RealRelation(RealRelation) = "relation",
    NumberField(NumberField) = "number-field",
    FieldElement(FieldElement) = "field-element",
    Precision(Precision) = "precision",
    RealBall(RealBallAnswer) = "real-ball",
    ComplexBall(ComplexBallAnswer) = "complex-ball",
    RoundedReal(RoundedReal) = "rounded-real",
    AssumptionScope(Assumptions) = "assumption-scope",
    Evidence(Evidence) = "evidence",
    Binary64Value(Binary64Value) = "binary64",
    RandomStream(RandomStream) = "random-stream",
    Polynomial(ErasedPolynomial) = "polynomial",
}

/// The value of the kind named `kind` with a copy of `payload`.
fn stored<T: AtomPayload + Clone>(kind: &str, payload: &T, context: &mut Context) -> Result<Value> {
    let Some(descriptor) = find_kind(kind) else {
        return Err(no_answer());
    };
    let copy = copied(payload, payload.atom_storage(), context)?;
    Value::from_atom(descriptor, copy, context)
}

/// A copy of `payload`, whose cost `storage` is checked and charged, one unit
/// for each node and each byte, before it is made.
pub(super) fn copied<T: Clone>(payload: &T, storage: Storage, context: &mut Context) -> Result<T> {
    context.check_storage(storage, LimitScope::Value)?;
    context.charge(storage.nodes.saturating_add(storage.bytes))?;
    Ok(payload.clone())
}

/// The error of a value whose kind has no answer.
fn no_answer() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "the value is of a kind that no answer has",
    )
}
