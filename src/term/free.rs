//! Iterative free-symbol discovery and listing with binding scope for
//! `substitute` and variable-position skipping for `derivative`.
//!
//! Traversal runs over an explicit heap stack of [`FreeStep`] frames without
//! native recursion:
//!
//! - `derivative(u, x, n)` skips child index `1` (`x`) only, so occurrences
//!   of `x` inside `u` remain free.
//! - `substitute(u, x1 = v1, ..., xk = vk)` binds `x1..xk` while visiting `u`,
//!   pops those `k` bindings via [`FreeStep::Unbind`] when `u` finishes, and
//!   then visits `v1..vk` under the outer bindings.

use std::cmp::Ordering;

use crate::{Context, Result};

use super::formal;
use super::node::{self, TermShape};
use super::order;
use super::sort;
use super::{CallClass, Term};

/// A step of the iterative free-symbol traversal.
enum FreeStep {
    /// Visit `Term` under the current binding stack.
    Visit(Term),
    /// Pop `usize` bound symbols after leaving a `substitute` target.
    Unbind(usize),
}

/// Returns `true` if `root` contains at least one free symbol.
pub(super) fn has_free_symbol(root: &Term, context: &mut Context) -> Result<bool> {
    let mut stack = vec![FreeStep::Visit(root.clone())];
    let mut bound: Vec<Term> = Vec::new();
    while let Some(step) = stack.pop() {
        context.charge(1)?;
        match step {
            FreeStep::Unbind(count) => {
                bound.truncate(bound.len().saturating_sub(count));
            }
            FreeStep::Visit(term) => {
                if visit_has_free(&term, &mut stack, &mut bound, context)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Returns the sorted, deduplicated names of all free symbols in `root`.
pub(super) fn free_symbols(root: &Term, context: &mut Context) -> Result<Vec<String>> {
    let found = collect_free_symbols(root, context)?;
    let unique = sort::unique_sorted(&found, context)?;
    symbol_names(&unique)
}

/// Collects every free-symbol occurrence in `root` into a list.
fn collect_free_symbols(root: &Term, context: &mut Context) -> Result<Vec<Term>> {
    let mut stack = vec![FreeStep::Visit(root.clone())];
    let mut bound: Vec<Term> = Vec::new();
    let mut found: Vec<Term> = Vec::new();
    while let Some(step) = stack.pop() {
        context.charge(1)?;
        match step {
            FreeStep::Unbind(count) => {
                bound.truncate(bound.len().saturating_sub(count));
            }
            FreeStep::Visit(term) => {
                collect_visit(&term, &mut stack, &mut bound, &mut found, context)?;
            }
        }
    }
    Ok(found)
}

/// Processes one visited term for `has_free_symbol`.
fn visit_has_free(
    term: &Term,
    stack: &mut Vec<FreeStep>,
    bound: &mut Vec<Term>,
    context: &mut Context,
) -> Result<bool> {
    if matches!(term.0.shape, TermShape::Symbol(_)) {
        return Ok(!is_bound(term, bound, context)?);
    }
    push_visit(term, stack, bound);
    Ok(false)
}

/// Processes one visited term for `collect_free_symbols`.
fn collect_visit(
    term: &Term,
    stack: &mut Vec<FreeStep>,
    bound: &mut Vec<Term>,
    found: &mut Vec<Term>,
    context: &mut Context,
) -> Result<()> {
    if matches!(term.0.shape, TermShape::Symbol(_)) {
        if !is_bound(term, bound, context)? {
            found.push(term.clone());
        }
        return Ok(());
    }
    push_visit(term, stack, bound);
    Ok(())
}

/// Pushes child visit steps and scope adjustments for a non-symbol `term`.
fn push_visit(term: &Term, stack: &mut Vec<FreeStep>, bound: &mut Vec<Term>) {
    match &term.0.shape {
        TermShape::Call(head) => {
            if matches!(head.class, CallClass::Formal)
                && head.name.as_ref() == "derivative"
                && term.0.children.len() == 3
            {
                stack.push(FreeStep::Visit(term.0.children[2].clone()));
                stack.push(FreeStep::Visit(term.0.children[0].clone()));
            } else if formal::is_substitute_call(term) {
                push_substitute_values(stack, &term.0.children);
                stack.push(FreeStep::Unbind((term.0.children.len() - 1) / 2));
                stack.push(FreeStep::Visit(term.0.children[0].clone()));
                push_substitute_bound(bound, &term.0.children);
            } else {
                push_children(stack, &term.0.children);
            }
        }
        TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => push_children(stack, &term.0.children),
        TermShape::Number(_) | TermShape::Constant(_) | TermShape::Symbol(_) => {}
    }
}

/// Pushes `children` in reverse onto `stack` so child 0 is popped first.
fn push_children(stack: &mut Vec<FreeStep>, children: &[Term]) {
    let mut index = children.len();
    while index > 0 {
        index -= 1;
        stack.push(FreeStep::Visit(children[index].clone()));
    }
}

/// Pushes the right-hand bound values `v_k ..= v_1` of a `substitute` call.
fn push_substitute_values(stack: &mut Vec<FreeStep>, children: &[Term]) {
    let mut index = children.len();
    while index >= 3 {
        index -= 2;
        stack.push(FreeStep::Visit(children[index + 1].clone()));
    }
}

/// Pushes the bound variable symbols `x_1 ..= x_k` onto `bound`.
fn push_substitute_bound(bound: &mut Vec<Term>, children: &[Term]) {
    let mut index = 1;
    while index + 1 < children.len() {
        bound.push(children[index].clone());
        index += 2;
    }
}

/// Returns `true` if `symbol` matches any symbol currently in `bound`.
fn is_bound(symbol: &Term, bound: &[Term], context: &mut Context) -> Result<bool> {
    let Some(name) = symbol.as_symbol() else {
        return Err(node::internal("a symbol without a name"));
    };
    is_bound_name(name, bound, context)
}

/// Searches `bound` from innermost to outermost, charging 1 unit and the byte
/// comparison per bound symbol.
fn is_bound_name(name: &str, bound: &[Term], context: &mut Context) -> Result<bool> {
    let mut index = bound.len();
    while index > 0 {
        index -= 1;
        context.charge(1)?;
        let Some(other) = bound[index].as_symbol() else {
            return Err(node::internal("a bound entry that is not a symbol"));
        };
        if order::order_names(name, other, context)? == Ordering::Equal {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Extracts the owned symbol names from a sorted list of symbol terms.
fn symbol_names(terms: &[Term]) -> Result<Vec<String>> {
    let mut names = Vec::with_capacity(terms.len());
    let mut index = 0;
    while index < terms.len() {
        let Some(name) = terms[index].as_symbol() else {
            return Err(node::internal("a free symbol entry that is not a symbol"));
        };
        names.push(String::from(name));
        index += 1;
    }
    Ok(names)
}
