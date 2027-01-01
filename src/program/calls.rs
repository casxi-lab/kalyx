//! The parts of an expression whose values the machine finds on their own.
//!
//! Such a part is the call of a user function, and what decides how the calls in
//! it run: a `derivative` or a `substitute` with a call in its first operand,
//! since a name that it binds is a symbol in the arguments there, and a
//! `piecewise` with a call in a branch, since the call in a branch that is not
//! chosen does not run. The rest of the expression is read as a text, in which
//! a new name stands for each part.

use std::collections::BTreeSet;

use crate::term::Term;
use crate::value::Value;
use crate::{Context, Error, ErrorKind, FaultKind, Result, registry};

use super::{CompiledNode, LiteralExpr, ProgExpr, SyntaxExpr};

/// The work units charged for each node before it is visited.
const VISIT_CHARGE: u64 = 1;

/// What the nodes of a unit say of its calls.
pub(crate) struct Calls {
    /// Whether the node with this index is or holds, in an expression, the call of a
    /// user function.
    held: Vec<bool>,
    /// The first number of the names of parts. No name in an expression has it.
    series: usize,
}

impl Calls {
    /// The calls in `nodes`, each of which the caller has charged.
    pub(crate) fn of(nodes: &[CompiledNode]) -> Self {
        let mut held: Vec<bool> = Vec::with_capacity(nodes.len());
        let mut taken = BTreeSet::new();
        for node in nodes {
            let mut is_call = false;
            if let Some(expr) = expression(node) {
                match expr {
                    SyntaxExpr::Call { name, .. } => is_call = is_user_function(name),
                    SyntaxExpr::Symbol(name) | SyntaxExpr::Derivative { variable: name, .. } => {
                        taken.extend(series_of(name));
                    }
                    SyntaxExpr::Substitute { bindings, .. } => {
                        taken.extend(bindings.iter().filter_map(|(name, _)| series_of(name)));
                    }
                    _ => {}
                }
            }
            let holds = |below: &usize| held.get(*below).copied().unwrap_or(false);
            let is_held = is_call || node.held().into_iter().any(holds);
            held.push(is_held);
        }
        // Of one more number than there are taken ones, one is free.
        let series = (0..=taken.len()).find(|series| !taken.contains(series));
        Self {
            held,
            series: series.unwrap_or_default(),
        }
    }

    /// Whether the node `node` is or holds a call.
    pub(super) fn holds(&self, node: usize) -> bool {
        self.held.get(node).copied().unwrap_or(false)
    }

    /// Whether the value of `expr` is found on its own.
    pub(super) fn is_apart(&self, expr: &SyntaxExpr) -> bool {
        match expr {
            SyntaxExpr::Call { name, .. } => is_user_function(name),
            SyntaxExpr::Derivative { expr: first, .. }
            | SyntaxExpr::Substitute { target: first, .. }
            | SyntaxExpr::RealRoot {
                polynomial: first, ..
            }
            | SyntaxExpr::ComplexRoot {
                polynomial: first, ..
            } => self.holds(*first),
            SyntaxExpr::Piecewise {
                then_branch,
                else_branch,
                ..
            } => self.holds(*then_branch) || self.holds(*else_branch),
            _ => false,
        }
    }

    /// The outermost parts below `root` whose values are found on their own, from the
    /// left to the right.
    pub(super) fn parts(
        &self,
        nodes: &[CompiledNode],
        root: usize,
        context: &mut Context,
    ) -> Result<Vec<usize>> {
        let mut parts = Vec::new();
        let mut steps = vec![root];
        while let Some(index) = steps.pop() {
            context.charge(VISIT_CHARGE)?;
            let Some(node) = nodes.get(index) else {
                continue;
            };
            if index != root && expression(node).is_some_and(|expr| self.is_apart(expr)) {
                parts.push(index);
                continue;
            }
            let below = node.held().into_iter().copied();
            steps.extend(below.filter(|below| self.holds(*below)));
        }
        // Parts are apart from each other, and the nodes are in postorder.
        parts.sort_unstable();
        Ok(parts)
    }

    /// The name of the part `index` in the text of an expression: no name that
    /// is written there, and a short one whatever those are.
    pub(super) fn name(&self, index: usize) -> String {
        format!("v{}_{index}", self.series)
    }
}

/// The number `N` if `name` begins as `vN_`.
fn series_of(name: &str) -> Option<usize> {
    let (series, _) = name.strip_prefix('v')?.split_once('_')?;
    series.parse().ok()
}

/// The expression that `node` is, if it is one.
pub(super) const fn expression(node: &CompiledNode) -> Option<&SyntaxExpr> {
    match node {
        CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(expr))) => Some(expr),
        _ => None,
    }
}

/// Whether `name`, the head of a call in an expression, is that of a user function.
pub(super) fn is_user_function(name: &str) -> bool {
    registry::lookup(name.as_bytes()).is_none()
}

/// The symbols that `value` can bring into an expression or a call: those of its term,
/// which `term` gives, those of the elements of a collection, and for a function its
/// free names without a captured value and the symbols of the captured values.
///
/// # Errors
///
/// `Fault(Unsupported)` for a value whose symbols are not known, and the request
/// failures of the walk.
pub(super) fn symbols_of(
    value: &Value,
    mut term: impl FnMut(&Value, &mut Context) -> Result<Term>,
    context: &mut Context,
) -> Result<BTreeSet<String>> {
    let mut symbols = BTreeSet::new();
    let mut values = vec![value.clone()];
    while let Some(value) = values.pop() {
        context.charge(VISIT_CHARGE)?;
        if let Some(function) = value.as_user_function() {
            for name in function.definition().free_names(context)? {
                if function.captured(&name).is_none() {
                    symbols.insert(name);
                }
            }
            values.extend(function.captures().map(|(_, value)| value.clone()));
        } else if value.as_truth().is_some() || value.as_text().is_some() {
            // Neither has a symbol.
        } else if let Some(elements) = elements(&value, context)? {
            values.extend(elements);
        } else {
            match term(&value, context) {
                Ok(term) => symbols.extend(term.free_symbols(context)?),
                Err(error) if matches!(error.kind(), ErrorKind::Fault(_)) => {
                    return Err(Error::new(
                        FaultKind::Unsupported,
                        None,
                        "the symbols of a value under a `derivative` or a `substitute` \
                         with a call are not known",
                    ));
                }
                Err(error) => return Err(error),
            }
        }
    }
    Ok(symbols)
}

/// The elements of `value` if it is a collection.
fn elements(value: &Value, context: &mut Context) -> Result<Option<Vec<Value>>> {
    Ok(if let Some(list) = value.as_list() {
        Some(list.iter(context)?.collect())
    } else if let Some(tuple) = value.as_tuple() {
        Some(tuple.iter(context)?.collect())
    } else if let Some(record) = value.as_record() {
        Some(record.values(context)?)
    } else if let Some(map) = value.as_map() {
        Some(map.values(context)?)
    } else {
        None
    })
}
