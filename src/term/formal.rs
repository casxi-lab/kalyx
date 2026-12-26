//! Formal special-form calls (`piecewise`, `derivative`, `substitute`) and
//! their accessors.
//!
//! Each special form is stored as a `TermShape::Call` with
//! [`CallClass::Formal`](super::CallClass::Formal) and its reserved head name:
//!
//! - `piecewise(condition, then_branch, else_branch)`: reduces `true` to
//!   `then_branch` and `false` to `else_branch` (the one term-core rule that
//!   may drop negative bases from the unselected branch), and otherwise stores
//!   the formal 3-argument call node.
//! - `derivative(expr, variable, order)`: checks that `expr` and `order` are
//!   values, `variable` is a valid non-reserved symbol name, and `order` is a
//!   non-negative integer bounded by `max_exponent`; order `0` returns `expr`,
//!   and positive orders store `[expr, symbol(variable), order]`.
//! - `substitute(expr, bindings...)`: checks that `expr` and all bound values
//!   are values, `bindings` is non-empty, all bound names are valid
//!   non-reserved symbol names without duplicates, sorts bindings by name,
//!   and stores `[expr, sym1, val1, ...]`.

use std::cmp::Ordering;

use crate::{Context, Error, FaultKind, Result};

use super::exponent;
use super::node::{self, CallHead, TermShape};
use super::order;
use super::sort::{self, SortItem};
use super::symbol;
use super::{CallClass, CondShape, Term};

/// A validated `(symbol, value)` binding pair for sorting by symbol name.
struct BindingItem {
    symbol: Term,
    value: Term,
}

impl SortItem for BindingItem {
    fn sort_term(&self) -> &Term {
        &self.symbol
    }

    fn sort_negative(&self) -> bool {
        false
    }
}

/// Builds `piecewise(condition, then_branch, else_branch)`.
pub(super) fn piecewise(
    condition: &Term,
    then_branch: &Term,
    else_branch: &Term,
    context: &mut Context,
) -> Result<Term> {
    if !node::is_condition(condition) {
        return Err(node::syntax_class_error(
            "the first argument of `piecewise` must be a condition",
        ));
    }
    if node::is_condition(then_branch) || node::is_condition(else_branch) {
        return Err(node::syntax_class_error(
            "the branches of `piecewise` must be values",
        ));
    }
    if let TermShape::Condition(CondShape::Truth(branch)) = &condition.0.shape {
        context.charge(1)?;
        if *branch {
            return Ok(then_branch.clone());
        }
        return Ok(else_branch.clone());
    }
    let head = CallHead {
        name: Box::from("piecewise"),
        class: CallClass::Formal,
    };
    node::make(
        TermShape::Call(head),
        vec![condition.clone(), then_branch.clone(), else_branch.clone()],
        context,
    )
}

/// Builds `derivative(expr, variable, order)`.
pub(super) fn derivative(
    expr: &Term,
    variable: &str,
    order_term: &Term,
    context: &mut Context,
) -> Result<Term> {
    if node::is_condition(expr) || node::is_condition(order_term) {
        return Err(node::syntax_class_error(
            "the arguments of `derivative` must be values",
        ));
    }
    symbol::check_name(variable)?;
    let value = match &order_term.0.shape {
        TermShape::Number(value) if value.is_integer() && !value.is_negative() => value,
        _ => {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "the order of `derivative` must be a non-negative integer",
            ));
        }
    };
    if value.is_zero() {
        context.charge(1)?;
        return Ok(expr.clone());
    }
    let _ = exponent::integer_exponent(value.numerator(), None, context)?;
    let variable_term = node::make_symbol(variable, context)?;
    let head = CallHead {
        name: Box::from("derivative"),
        class: CallClass::Formal,
    };
    node::make(
        TermShape::Call(head),
        vec![expr.clone(), variable_term, order_term.clone()],
        context,
    )
}

/// Builds `substitute(expr, bindings...)` with bindings sorted by symbol name.
pub(super) fn substitute(
    expr: &Term,
    bindings: &[(&str, Term)],
    context: &mut Context,
) -> Result<Term> {
    if node::is_condition(expr) {
        return Err(node::syntax_class_error(
            "the target of `substitute` must be a value",
        ));
    }
    if bindings.is_empty() {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "`substitute` requires at least one binding",
        ));
    }
    validate_bindings(bindings)?;
    let items = build_binding_items(bindings, context)?;
    let positions = sort::sorted_order(&items, context)?;
    let children = flatten_unique_bindings(expr, &items, &positions, context)?;
    let head = CallHead {
        name: Box::from("substitute"),
        class: CallClass::Formal,
    };
    node::make(TermShape::Call(head), children, context)
}

/// Validates every binding name and value before any node or work is charged.
fn validate_bindings(bindings: &[(&str, Term)]) -> Result<()> {
    let mut index = 0;
    while index < bindings.len() {
        symbol::check_name(bindings[index].0)?;
        if node::is_condition(&bindings[index].1) {
            return Err(node::syntax_class_error(
                "every bound value of `substitute` must be a value",
            ));
        }
        index += 1;
    }
    Ok(())
}

/// Constructs symbol terms for each binding.
fn build_binding_items(
    bindings: &[(&str, Term)],
    context: &mut Context,
) -> Result<Vec<BindingItem>> {
    let mut items = Vec::with_capacity(bindings.len());
    let mut index = 0;
    while index < bindings.len() {
        let symbol = node::make_symbol(bindings[index].0, context)?;
        items.push(BindingItem {
            symbol,
            value: bindings[index].1.clone(),
        });
        index += 1;
    }
    Ok(items)
}

/// Checks adjacent sorted bindings for duplicates and flattens `[expr, sym1, val1, ...]`.
fn flatten_unique_bindings(
    expr: &Term,
    items: &[BindingItem],
    positions: &[usize],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let capacity = positions.len().saturating_mul(2).saturating_add(1);
    let mut children = Vec::with_capacity(capacity);
    children.push(expr.clone());
    let mut index = 0;
    while index < positions.len() {
        context.charge(1)?;
        let item = sort::item_at(items, positions, index)?;
        if index > 0 {
            let previous = sort::item_at(items, positions, index - 1)?;
            if order::compare(&previous.symbol, &item.symbol, context)? == Ordering::Equal {
                return Err(Error::new(
                    FaultKind::Syntax,
                    None,
                    "duplicate binding variable in `substitute`",
                ));
            }
        }
        children.push(item.symbol.clone());
        children.push(item.value.clone());
        index += 1;
    }
    Ok(children)
}

/// Returns `(expr, variable, order)` when `term` is a formal `derivative` node.
pub(super) fn as_derivative(term: &Term) -> Option<(&Term, &str, &Term)> {
    let TermShape::Call(head) = &term.0.shape else {
        return None;
    };
    if !matches!(head.class, CallClass::Formal)
        || head.name.as_ref() != "derivative"
        || term.0.children.len() != 3
    {
        return None;
    }
    let variable = term.0.children[1].as_symbol()?;
    Some((&term.0.children[0], variable, &term.0.children[2]))
}

/// Whether a node of `shape` over `children` is a `piecewise` that holds a
/// negative power, in its condition or in a branch, or a `substitute` whose
/// target holds one. Such a call does not evaluate that power at every point
/// where it is evaluated itself, or evaluates it at another value of a bound
/// name, so the base of the power does not tell where the call is undefined.
/// The bound values of a `substitute` are always evaluated.
pub(super) fn scopes_negative(shape: &TermShape, children: &[Term]) -> bool {
    match formal_name(shape) {
        Some("piecewise") => any_negative(children),
        Some("substitute") => first_negative(children),
        _ => false,
    }
}

/// Whether `term` is a scoped call, which a witness keeps as a whole: a call
/// of [`scopes_negative`], or a `derivative` whose first operand holds one at
/// any depth.
pub(super) fn is_scoped_call(term: &Term) -> bool {
    let children = &term.0.children;
    match formal_name(&term.0.shape) {
        Some("piecewise") => term.0.negative,
        Some("substitute") => first_negative(children),
        Some("derivative") => !children.is_empty() && children[0].0.scoped,
        _ => false,
    }
}

/// The name of the special form of which `shape` is a call.
fn formal_name(shape: &TermShape) -> Option<&str> {
    match shape {
        TermShape::Call(head) if matches!(head.class, CallClass::Formal) => {
            Some(head.name.as_ref())
        }
        _ => None,
    }
}

/// Whether the first of `children` holds a negative power.
fn first_negative(children: &[Term]) -> bool {
    !children.is_empty() && children[0].0.negative
}

/// Whether one of `children` holds a negative power.
fn any_negative(children: &[Term]) -> bool {
    let mut index = 0;
    while index < children.len() {
        if children[index].0.negative {
            return true;
        }
        index += 1;
    }
    false
}

/// Returns `true` when `term` is a well-shaped formal `substitute` call.
pub(super) fn is_substitute_call(term: &Term) -> bool {
    let TermShape::Call(head) = &term.0.shape else {
        return false;
    };
    matches!(head.class, CallClass::Formal)
        && head.name.as_ref() == "substitute"
        && term.0.children.len() >= 3
        && term.0.children.len() % 2 == 1
}

/// Returns the target `expr` when `term` is a formal `substitute` node.
pub(super) fn as_substitute_target(term: &Term) -> Option<&Term> {
    if !is_substitute_call(term) {
        return None;
    }
    term.0.children.first()
}

/// Returns the number of `(variable, value)` bindings when `term` is a formal `substitute` node.
pub(super) fn substitute_binding_count(term: &Term) -> Option<usize> {
    if !is_substitute_call(term) {
        return None;
    }
    Some((term.0.children.len() - 1) / 2)
}

/// Returns `(variable, value)` at `index` when `term` is a formal `substitute` node.
pub(super) fn substitute_binding(term: &Term, index: usize) -> Option<(&str, &Term)> {
    let count = substitute_binding_count(term)?;
    if index >= count {
        return None;
    }
    let name_index = 1 + index * 2;
    let name = term.0.children.get(name_index)?.as_symbol()?;
    let value = term.0.children.get(name_index + 1)?;
    Some((name, value))
}
