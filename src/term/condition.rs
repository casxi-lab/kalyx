//! Condition terms of rank 7, two-class validation, and strong Kleene
//! structural normalization.
//!
//! A condition is a term of kind [`TermKind::Condition`](super::TermKind::Condition)
//! and rank 7: a truth constant (`true` or `false`), a comparison of two
//! values, a property predicate `is_<property>(u)`, `defined(u)`, or a
//! connective (`not`, `and`, `or`).
//!
//! Values (ranks 0..=6) and conditions (rank 7) are two disjoint syntax
//! classes: value constructors reject conditions, comparisons and predicates
//! reject condition operands, and connectives reject value operands, all with
//! `Fault(Syntax)`.
//!
//! Connectives apply only strong Kleene structural identities:
//! $\lnot \mathrm{true} = \mathrm{false}$, $\lnot \mathrm{false} = \mathrm{true}$,
//! $\lnot \lnot c = c$, flattening nested `and` into `and` and nested `or`
//! into `or`, absorbing `false` in `and` and `true` in `or`, skipping `true`
//! in `and` and `false` in `or`, sorting operands in the total term order,
//! and removing duplicate operands. Complementary operands such as `c` and
//! `not(c)` are never cancelled.

use crate::{Context, Error, FaultKind, Result, Span};

use super::node::{self, TermShape};
use super::sort;
use super::symbol;
use super::{CondShape, Relation, Term};

/// Checks that `name` is one of the nine lowercase property names of the
/// assumption system; charges nothing.
///
/// # Errors
///
/// `Fault(Syntax)` with the span of the first character disallowed in an
/// identifier (or `0..0` for an empty name), or with `0..name.len()` when
/// `name` is an identifier other than the nine property names.
pub(crate) fn check_property_name(name: &str) -> Result<()> {
    if let Some(span) = symbol::invalid_span(name.as_bytes()) {
        return Err(Error::new(
            FaultKind::Syntax,
            Some(span),
            "a property name is a letter or `_` followed by letters, digits and `_`",
        ));
    }
    if !is_known_property(name) {
        return Err(Error::new(
            FaultKind::Syntax,
            Span::new(0, name.len()),
            "unknown property name",
        ));
    }
    Ok(())
}

/// Whether `name` is one of the nine property keywords.
fn is_known_property(name: &str) -> bool {
    matches!(
        name,
        "complex"
            | "real"
            | "integer"
            | "positive"
            | "negative"
            | "nonnegative"
            | "nonpositive"
            | "zero"
            | "nonzero"
    )
}

/// The truth constant `true` or `false`.
pub(super) fn truth(value: bool, context: &mut Context) -> Result<Term> {
    node::make(
        TermShape::Condition(CondShape::Truth(value)),
        Vec::new(),
        context,
    )
}

/// The comparison `left relation right` of two value terms.
pub(super) fn comparison(
    relation: Relation,
    left: &Term,
    right: &Term,
    context: &mut Context,
) -> Result<Term> {
    if node::is_condition(left) || node::is_condition(right) {
        return Err(node::syntax_class_error(
            "a condition cannot be an operand of a comparison",
        ));
    }
    node::make(
        TermShape::Condition(CondShape::Comparison(relation)),
        vec![left.clone(), right.clone()],
        context,
    )
}

/// The property predicate `is_<name>(operand)` on a value term.
pub(super) fn property(name: &str, operand: &Term, context: &mut Context) -> Result<Term> {
    check_property_name(name)?;
    if node::is_condition(operand) {
        return Err(node::syntax_class_error(
            "a condition cannot be the operand of a property predicate",
        ));
    }
    node::make(
        TermShape::Condition(CondShape::Predicate(String::from(name))),
        vec![operand.clone()],
        context,
    )
}

/// The definedness predicate `defined(operand)` on a value term.
pub(super) fn defined(operand: &Term, context: &mut Context) -> Result<Term> {
    if node::is_condition(operand) {
        return Err(node::syntax_class_error(
            "a condition cannot be the operand of `defined`",
        ));
    }
    node::make(
        TermShape::Condition(CondShape::Defined),
        vec![operand.clone()],
        context,
    )
}

/// Strong Kleene negation `not(operand)`.
pub(super) fn not(operand: &Term, context: &mut Context) -> Result<Term> {
    if !node::is_condition(operand) {
        return Err(node::syntax_class_error(
            "the operand of `not` must be a condition",
        ));
    }
    context.charge(1)?;
    match &operand.0.shape {
        TermShape::Condition(CondShape::Truth(value)) => truth(!*value, context),
        TermShape::Condition(CondShape::Not) => node::first_child(operand),
        _ => node::make(
            TermShape::Condition(CondShape::Not),
            vec![operand.clone()],
            context,
        ),
    }
}

/// Strong Kleene conjunction `and(operands...)`.
pub(super) fn and(operands: &[Term], context: &mut Context) -> Result<Term> {
    combine(true, operands, context)
}

/// Strong Kleene disjunction `or(operands...)`.
pub(super) fn or(operands: &[Term], context: &mut Context) -> Result<Term> {
    combine(false, operands, context)
}

/// Combines `operands` as `and` (`is_and == true`) or `or` (`is_and == false`).
///
/// All top-level operands are checked to be conditions before any short-circuit
/// or charge, so `and(&[false, x])` with a value `x` always fails with
/// `Fault(Syntax)`.
fn combine(is_and: bool, operands: &[Term], context: &mut Context) -> Result<Term> {
    check_all_conditions(operands)?;
    let mut pending = push_reversed(operands);
    let Some(items) = drain_connective(is_and, &mut pending, context)? else {
        return truth(!is_and, context);
    };
    let unique = sort::unique_sorted(&items, context)?;
    finish_connective(is_and, unique, context)
}

/// Verifies that every element of `operands` is a condition.
fn check_all_conditions(operands: &[Term]) -> Result<()> {
    let mut index = 0;
    while index < operands.len() {
        if !node::is_condition(&operands[index]) {
            return Err(node::syntax_class_error(
                "every operand of a connective must be a condition",
            ));
        }
        index += 1;
    }
    Ok(())
}

/// Builds the initial LIFO worklist from `operands` in reverse order so the
/// first operand is popped first.
fn push_reversed(operands: &[Term]) -> Vec<Term> {
    let mut pending = Vec::with_capacity(operands.len());
    let mut index = operands.len();
    while index > 0 {
        index -= 1;
        pending.push(operands[index].clone());
    }
    pending
}

/// Pushes clones of `children` in reverse onto `pending`.
fn push_children_reversed(pending: &mut Vec<Term>, children: &[Term]) {
    let mut index = children.len();
    while index > 0 {
        index -= 1;
        pending.push(children[index].clone());
    }
}

/// Drains `pending` iteratively, charging 1 per popped item, flattening nested
/// connectives of the same kind, skipping identity truth values, and detecting
/// the absorbing truth value (`false` for `and`, `true` for `or`). Returns
/// `Ok(None)` when absorbed, or `Ok(Some(items))` otherwise.
fn drain_connective(
    is_and: bool,
    pending: &mut Vec<Term>,
    context: &mut Context,
) -> Result<Option<Vec<Term>>> {
    let mut items = Vec::new();
    let mut absorbed = false;
    while let Some(item) = pending.pop() {
        context.charge(1)?;
        if !absorbed && take_connective_item(is_and, item, pending, &mut items)? {
            absorbed = true;
        }
    }
    if absorbed {
        return Ok(None);
    }
    Ok(Some(items))
}

/// Processes one popped item of a connective; returns `Ok(true)` if it is the
/// absorbing truth value.
fn take_connective_item(
    is_and: bool,
    item: Term,
    pending: &mut Vec<Term>,
    items: &mut Vec<Term>,
) -> Result<bool> {
    match &item.0.shape {
        TermShape::Condition(CondShape::Truth(value)) => {
            if *value != is_and {
                Ok(true)
            } else {
                Ok(false)
            }
        }
        TermShape::Condition(CondShape::And) if is_and => {
            push_children_reversed(pending, &item.0.children);
            Ok(false)
        }
        TermShape::Condition(CondShape::Or) if !is_and => {
            push_children_reversed(pending, &item.0.children);
            Ok(false)
        }
        TermShape::Condition(_) => {
            items.push(item);
            Ok(false)
        }
        _ => Err(node::internal("a non-condition inside a connective")),
    }
}

/// Builds the canonical condition from sorted, deduplicated non-identity
/// operands `unique`.
fn finish_connective(is_and: bool, mut unique: Vec<Term>, context: &mut Context) -> Result<Term> {
    if unique.is_empty() {
        return truth(is_and, context);
    }
    if unique.len() == 1 {
        return match unique.pop() {
            Some(only) => Ok(only),
            None => Err(node::internal("a condition item disappeared")),
        };
    }
    let shape = if is_and {
        CondShape::And
    } else {
        CondShape::Or
    };
    node::make(TermShape::Condition(shape), unique, context)
}
