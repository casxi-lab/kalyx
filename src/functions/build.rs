//! Iterative explicit-stack builders for [`FunctionValue`] from parsed syntax
//! trees and from canonical [`Term`] values.
//!
//! Neither builder uses native recursion: both run over explicit heap stacks
//! and charge every visited node. Assumptions are merged here, never consulted.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::Assumptions;
use crate::number::Rational;
use crate::registry::{self, FunctionId, FunctionRecord};
use crate::syntax::tree::{
    SyntaxBindingNode, SyntaxNode, SyntaxOperand, SyntaxOperator, SyntaxRange, SyntaxShape,
    SyntaxTree, text_at,
};
use crate::term::{CallClass, CondShape, Relation, Term, TermKind, integer_exponent};
use crate::{Context, Error, FaultKind, Result};

use super::FunctionValue;
use super::domain;
use super::witness;

/// Work units charged per syntax or term build step.
const BUILD_CHARGE: u64 = 1;

#[cfg(test)]
mod call_registry_counters {
    use std::cell::Cell;

    thread_local! {
        static TERM_CALL_COUNT: Cell<u64> = const { Cell::new(0) };
        static TERM_CONSTANT_COUNT: Cell<u64> = const { Cell::new(0) };
        static REGISTRY_RECORD_COUNT: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record_term_call() {
        TERM_CALL_COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    pub(super) fn record_term_constant() {
        TERM_CONSTANT_COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    pub(super) fn record_registry_record() {
        REGISTRY_RECORD_COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    pub(super) fn term_call_count() -> u64 {
        TERM_CALL_COUNT.with(Cell::get)
    }

    pub(super) fn term_constant_count() -> u64 {
        TERM_CONSTANT_COUNT.with(Cell::get)
    }

    pub(super) fn registry_record_count() -> u64 {
        REGISTRY_RECORD_COUNT.with(Cell::get)
    }

    pub(super) fn reset() {
        TERM_CALL_COUNT.with(|count| count.set(0));
        TERM_CONSTANT_COUNT.with(|count| count.set(0));
        REGISTRY_RECORD_COUNT.with(|count| count.set(0));
    }
}

#[cfg(test)]
pub(super) fn record_term_call() {
    call_registry_counters::record_term_call();
}

#[cfg(test)]
pub(crate) fn term_call_count() -> u64 {
    call_registry_counters::term_call_count()
}

#[cfg(test)]
pub(crate) fn term_constant_count() -> u64 {
    call_registry_counters::term_constant_count()
}

#[cfg(test)]
pub(crate) fn registry_record_count() -> u64 {
    call_registry_counters::registry_record_count()
}

#[cfg(test)]
pub(crate) fn reset_call_registry_counters() {
    call_registry_counters::reset();
}

/// What a name in an expression stands for.
pub(crate) struct NamedValue<'a> {
    pub(crate) term: Term,
    /// The condition and the assumptions of the stored function value whose term it
    /// is, if it is one.
    pub(crate) stored: Option<(Term, &'a Assumptions)>,
}

/// The names of an expression that stand for a value, and their places in its
/// syntax tree.
#[derive(Default)]
pub(crate) struct Names<'a> {
    /// Each name once, with its value or the fault that it has when the building
    /// comes to it.
    pub(crate) values: Vec<(String, Result<NamedValue<'a>>)>,
    /// The nodes that take a value, each with the position of its name.
    pub(crate) nodes: BTreeMap<usize, usize>,
    /// Where all these names are written.
    pub(crate) ranges: Vec<SyntaxRange>,
    /// Where the orders of a `derivative` start in the text that have the value 0, but for
    /// numerals. They are known when a name with a value is in the first operand of a call.
    pub(crate) zeros: BTreeSet<usize>,
    /// Whether the syntax tree is of another text than the request has.
    pub(crate) is_rewritten: bool,
    /// The assumptions of the names that the building of a function value came to,
    /// in the order of the names.
    pub(crate) reached: Vec<&'a Assumptions>,
}

/// Intermediate bottom-up result during function-value construction.
struct BuiltValue {
    term: Term,
    condition: Term,
    had_undefined_branch: bool,
}

/// One step on the explicit heap stack of [`build_from_syntax`].
#[derive(Clone, Copy, Debug)]
enum SyntaxStep {
    Eval {
        index: usize,
        opaque: bool,
    },
    Finish(usize),
    PiecewiseBranch {
        index: usize,
        range: SyntaxRange,
        condition: usize,
        then_branch: usize,
        else_branch: usize,
        opaque: bool,
    },
    PiecewiseSelected {
        index: usize,
        range: SyntaxRange,
        condition: usize,
        selected: usize,
    },
    PiecewiseSingleUndefined {
        index: usize,
        range: SyntaxRange,
        condition: usize,
        branch: usize,
        negate_cond: bool,
    },
    PiecewiseBoth {
        index: usize,
        range: SyntaxRange,
        condition: usize,
        then_branch: usize,
        else_branch: usize,
        opaque: bool,
    },
}

/// Builds a [`FunctionValue`] from the postorder syntax tree `tree` of `source`,
/// in which `names` stand for their values. The assumptions of those that the
/// building comes to are merged with `assumptions`.
pub(crate) fn build_from_syntax(
    source: &str,
    tree: SyntaxTree,
    names: &mut Names<'_>,
    mut assumptions: Assumptions,
    context: &mut Context,
) -> Result<FunctionValue> {
    let whole = SyntaxRange::new(0, source.len());
    let (root, nodes) = build_root(source, tree, names, Within::default(), context)?;
    let taken = names
        .nodes
        .iter()
        .filter(|(node, _)| nodes[**node].is_none());
    let positions: BTreeSet<_> = taken.map(|(_, position)| *position).collect();
    for position in positions {
        let value = names.values[position].1.as_ref().ok();
        if let Some((_, stored)) = value.and_then(|value| value.stored.as_ref()) {
            assumptions = assumptions.merge(stored, context)?;
            names.reached.push(stored);
        }
    }

    let (clean_term, witness_cond) = spanned(
        witness::remove_negative_exponents(&root.term, context),
        whole,
    )?;
    let final_cond = spanned(
        domain::conjoin(&[root.condition, witness_cond], context),
        whole,
    )?;
    spanned(
        FunctionValue::separated(clean_term, final_cond, assumptions, context),
        whole,
    )
}

/// The term that [`build_from_syntax`] builds for a part of an expression that is `within`
/// it: `tree` is the syntax tree of `source`, the text of this part, with `names`.
pub(crate) fn build_part(
    source: &str,
    tree: SyntaxTree,
    names: &Names<'_>,
    within: Within,
    context: &mut Context,
) -> Result<Term> {
    Ok(build_root(source, tree, names, within, context)?.0.term)
}

/// What is around a part of an expression.
#[derive(Clone, Copy, Default)]
pub(crate) struct Within {
    /// The first operand of a call or a `defined`: a `piecewise` with two equal branches
    /// stays there.
    pub(crate) opaque: bool,
    /// A `defined`.
    pub(crate) defined: bool,
    /// The first operand of a `derivative` or a `substitute`, outside the numbers and the
    /// `defined` in it: the condition of a stored function value is there a part of its
    /// term.
    pub(crate) in_term: bool,
}

/// Builds the root of `tree`, and gives also the nodes that the building did not come to.
fn build_root(
    source: &str,
    tree: SyntaxTree,
    names: &Names<'_>,
    within: Within,
    context: &mut Context,
) -> Result<(BuiltValue, Vec<Option<SyntaxNode>>)> {
    let whole = SyntaxRange::new(0, source.len());
    let count = tree.nodes.len();
    if count == 0 {
        return Err(Error::new(
            FaultKind::Internal,
            whole.span(),
            "a syntax tree without a root",
        ));
    }
    let root_index = count - 1;
    let mut nodes: Vec<Option<SyntaxNode>> = tree.nodes.into_iter().map(Some).collect();
    let mut vals: Vec<Option<BuiltValue>> = (0..count).map(|_| None).collect();
    let mut stack = vec![SyntaxStep::Eval {
        index: root_index,
        opaque: within.opaque,
    }];

    let mut around = Around::default();
    around.regions.push(Region {
        last: root_index,
        stored_only: within.defined,
        in_term: within.in_term,
    });
    while let Some(step) = stack.pop() {
        let named = run_named_step(
            source,
            step,
            names,
            &mut around,
            &mut nodes,
            &mut vals,
            context,
        )?;
        if let Some(in_defined) = named {
            run_syntax_step(
                source, in_defined, step, &mut nodes, &mut vals, &mut stack, context,
            )?;
        }
    }
    let root = take_val(&mut vals, root_index, whole)?;
    Ok((root, nodes))
}

/// How a part of the syntax tree keeps the conditions of what is built in it.
#[derive(Clone, Copy, Default)]
struct Region {
    /// The last node of the part.
    last: usize,
    /// In a `defined`: the conditions are only those of stored function values.
    stored_only: bool,
    /// In the first operand of a `derivative` or a `substitute`, which has a term and no
    /// condition: that of a stored function value is a part of its term.
    in_term: bool,
}

/// The regions around a step, the innermost last, and where the last name starts that
/// brought a condition beside its term.
#[derive(Default)]
struct Around {
    regions: Vec<Region>,
    latest: Option<usize>,
}

impl Around {
    /// Adds the regions of the operands of `shape`, which is in the region `outer`.
    /// `is_zero` tells whether the order at a node is 0.
    fn enter(&mut self, shape: &SyntaxShape, outer: Region, is_zero: impl Fn(usize) -> bool) {
        let part = |last: usize| Region { last, ..outer };
        // A term with a pole is no number.
        let number = |last: usize| Region {
            last,
            in_term: false,
            ..outer
        };
        let call = |last: usize| Region {
            last,
            in_term: true,
            ..outer
        };
        match shape {
            SyntaxShape::Defined(last) => self.regions.push(Region {
                last: *last,
                stored_only: true,
                in_term: false,
            }),
            SyntaxShape::Derivative { expr, order, .. } => {
                // With the order 0 this is the first operand itself.
                let expr = if is_zero(*order) {
                    part(*expr)
                } else {
                    call(*expr)
                };
                self.regions.extend([number(*order), expr]);
            }
            SyntaxShape::Substitute { target, .. } => self.regions.push(call(*target)),
            SyntaxShape::Power { base, exponent, .. } if outer.in_term => {
                self.regions.extend([number(*exponent), part(*base)]);
            }
            // The polynomial of a root has no names and needs all its conditions.
            SyntaxShape::RealRoot { polynomial, index }
            | SyntaxShape::ComplexRoot { polynomial, index } => {
                let last = *polynomial;
                let polynomial = Region {
                    last,
                    ..Region::default()
                };
                self.regions.extend([number(*index), polynomial]);
            }
            _ => {}
        }
    }
}

/// Executes `step` where a value of `names` changes what it does: at a name, in a
/// `defined` around one and at a node with a number that has the condition of one.
/// Otherwise returns whether the step is in a `defined`.
fn run_named_step(
    source: &str,
    step: SyntaxStep,
    names: &Names<'_>,
    around: &mut Around,
    nodes: &mut [Option<SyntaxNode>],
    vals: &mut [Option<BuiltValue>],
    context: &mut Context,
) -> Result<Option<bool>> {
    let (index, opaque) = match step {
        _ if names.values.is_empty() => return Ok(Some(false)),
        SyntaxStep::Eval { index, opaque } | SyntaxStep::PiecewiseBoth { index, opaque, .. } => {
            (index, opaque)
        }
        SyntaxStep::Finish(index) => (index, false),
        _ => return Ok(Some(false)),
    };
    while around
        .regions
        .pop_if(|region| region.last < index)
        .is_some()
    {}
    let region = around.regions.last().copied().unwrap_or_default();
    let Some(Some(node)) = nodes.get(index) else {
        return Ok(Some(region.stored_only));
    };
    let range = node.range;
    let has_stored = around.latest >= Some(range.start);
    let stored_only = match node.shape {
        SyntaxShape::Defined(_) => has_stored,
        _ => region.stored_only,
    };
    let number = match node.shape {
        SyntaxShape::Power { exponent, .. } => Some(exponent),
        SyntaxShape::Derivative { order, .. } => Some(order),
        SyntaxShape::RealRoot { index, .. } | SyntaxShape::ComplexRoot { index, .. } => Some(index),
        _ => None,
    };
    let number = number.filter(|_| region.in_term && has_stored);
    let built = if let Some(position) = names.nodes.get(&index) {
        take_node(nodes, index, range)?;
        context.charge_at(BUILD_CHARGE, range.span())?;
        let value = names.values[*position].1.as_ref();
        let value = value.map_err(Error::clone)?;
        match &value.stored {
            Some((condition, _)) if region.in_term => {
                let mut built = term_value(&value.term, opaque, false, context)?;
                built.term = with_condition(&value.term, condition, &built.condition, context)?;
                built.condition = Term::truth(true, context)?;
                built
            }
            Some((condition, _)) => {
                around.latest = Some(range.start);
                BuiltValue {
                    term: value.term.clone(),
                    condition: condition.clone(),
                    had_undefined_branch: false,
                }
            }
            None => term_value(&value.term, opaque, region.stored_only, context)?,
        }
    } else if (stored_only || number.is_some()) && matches!(step, SyntaxStep::Finish(_)) {
        let node = take_node(nodes, index, range)?;
        let value = number.and_then(|number| vals.get_mut(number)?.as_mut());
        let held = match value {
            Some(value) => {
                let truth = Term::truth(true, context)?;
                Some(std::mem::replace(&mut value.condition, truth))
            }
            None => None,
        };
        let mut built = finish_syntax_node(source, node, stored_only, vals, context)?;
        if let Some(held) = held {
            let truth = Term::truth(true, context)?;
            built.term = with_condition(&built.term, &held, &truth, context)?;
        }
        built
    } else {
        let is_zero = |order: usize| match nodes.get(order) {
            Some(Some(order)) => match &order.shape {
                SyntaxShape::Number(order) => order.is_zero(),
                _ => names.zeros.contains(&order.range.start),
            },
            _ => false,
        };
        around.enter(&node.shape, region, is_zero);
        return Ok(Some(region.stored_only));
    };
    store_val(vals, index, built, range)?;
    Ok(None)
}

/// `term` with a part that has no value where `condition` is not true, for a place that
/// has no condition. The parts of the condition that `own` has too, the condition of
/// `term` itself, are left out. A part `b != 0` is the summand $0 \cdot b^{-1}$.
fn with_condition(
    term: &Term,
    condition: &Term,
    own: &Term,
    context: &mut Context,
) -> Result<Term> {
    if domain::is_truth(condition) == Some(true) {
        return Ok(term.clone());
    }
    let zero = Term::number(Rational::from(0_i64), context)?;
    let one = Term::number(Rational::from(1_i64), context)?;
    let mut summands = vec![term.clone()];
    // Both conditions have their parts in the order of the terms.
    let mut own = parts_of(own).iter().peekable();
    for part in parts_of(condition) {
        let mut order = Ordering::Greater;
        while let Some(next) = own.peek() {
            order = next.compare(part, context)?;
            if order != Ordering::Less {
                break;
            }
            own.next();
        }
        if order == Ordering::Equal {
            continue;
        }
        let base = match part.as_condition() {
            Some((CondShape::Comparison(Relation::Ne), [left, right])) => {
                Term::sum(&[left.clone(), right.negate(context)?], context)?
            }
            _ => Term::piecewise(part, &one, &zero, context)?,
        };
        summands.push(Term::product(
            &[zero.clone(), base.power(-1, context)?],
            context,
        )?);
    }
    Term::sum(&summands, context)
}

/// The conditions that `condition` joins with `and`.
fn parts_of(condition: &Term) -> &[Term] {
    match condition.as_condition() {
        Some((CondShape::And, parts)) => parts,
        _ => std::slice::from_ref(condition),
    }
}

/// The condition `defined`, but false where `condition` is not true. A point at
/// which `condition` itself has no value is one of these, and no error.
fn defined_where(defined: Term, condition: &Term, context: &mut Context) -> Result<Term> {
    match domain::is_truth(condition) {
        Some(true) => Ok(defined),
        Some(false) => Term::truth(false, context),
        None => {
            let one = Term::number(Rational::from(1_i64), context)?;
            let zero = Term::number(Rational::from(0_i64), context)?;
            let holds = Term::piecewise(condition, &one, &zero, context)?;
            let holds = Term::defined(&Term::call("log", &[holds], context)?, context)?;
            domain::conjoin(&[defined, holds], context)
        }
    }
}

/// Executes one step of the syntax builder stack, which is `in_defined` or not.
fn run_syntax_step(
    source: &str,
    in_defined: bool,
    step: SyntaxStep,
    nodes: &mut [Option<SyntaxNode>],
    vals: &mut [Option<BuiltValue>],
    stack: &mut Vec<SyntaxStep>,
    context: &mut Context,
) -> Result<()> {
    let whole = SyntaxRange::new(0, source.len());
    match step {
        SyntaxStep::Eval { index, opaque } => {
            eval_syntax_node(source, whole, index, opaque, nodes, vals, stack, context)
        }
        SyntaxStep::Finish(index) => {
            let node = take_node(nodes, index, whole)?;
            let range = node.range;
            let built = finish_syntax_node(source, node, false, vals, context)?;
            store_val(vals, index, built, range)
        }
        SyntaxStep::PiecewiseBranch {
            index,
            range,
            condition,
            then_branch,
            else_branch,
            opaque,
        } => dispatch_syntax_piecewise(
            index,
            range,
            condition,
            then_branch,
            else_branch,
            opaque,
            nodes,
            vals,
            stack,
            context,
        ),
        SyntaxStep::PiecewiseSelected {
            index,
            range,
            condition,
            selected,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let cond_val = take_val(vals, condition, range)?;
            let sel_val = take_val(vals, selected, range)?;
            let cond = spanned(
                domain::conjoin(&[cond_val.condition, sel_val.condition], context),
                range,
            )?;
            store_val(
                vals,
                index,
                BuiltValue {
                    term: sel_val.term,
                    condition: cond,
                    had_undefined_branch: cond_val.had_undefined_branch
                        || sel_val.had_undefined_branch,
                },
                range,
            )
        }
        SyntaxStep::PiecewiseSingleUndefined {
            index,
            range,
            condition,
            branch,
            negate_cond,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let cond_val = take_val(vals, condition, range)?;
            let branch_val = take_val(vals, branch, range)?;
            let guard = if negate_cond {
                spanned(Term::not(&cond_val.term, context), range)?
            } else {
                cond_val.term
            };
            let cond = spanned(
                domain::conjoin(&[cond_val.condition, guard, branch_val.condition], context),
                range,
            )?;
            if domain::is_truth(&cond) == Some(false) {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "the domain condition of `piecewise` is false",
                ));
            }
            store_val(
                vals,
                index,
                BuiltValue {
                    term: branch_val.term,
                    condition: cond,
                    had_undefined_branch: true,
                },
                range,
            )
        }
        SyntaxStep::PiecewiseBoth {
            index,
            range,
            condition,
            then_branch,
            else_branch,
            opaque,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let cond_val = take_val(vals, condition, range)?;
            let then_val = take_val(vals, then_branch, range)?;
            let else_val = take_val(vals, else_branch, range)?;
            let parts = [&cond_val, &then_val, &else_val];
            let parts = parts.map(|part| domain::is_truth(&part.condition));
            let bare = in_defined && parts == [Some(true); 3];
            let mut built = spanned(
                combine_piecewise_both(cond_val, then_val, else_val, !opaque, context),
                range,
            )?;
            if bare {
                built.condition = Term::truth(true, context)?;
            }
            store_val(vals, index, built, range)
        }
    }
}

/// Evaluates a syntax leaf, schedules `piecewise` condition-first, or pushes
/// composite children in reverse order before `Finish`.
#[expect(
    clippy::too_many_arguments,
    reason = "syntax builder evaluation carries node index, opacity, and explicit stack slices"
)]
fn eval_syntax_node(
    source: &str,
    whole: SyntaxRange,
    index: usize,
    opaque: bool,
    nodes: &mut [Option<SyntaxNode>],
    vals: &mut [Option<BuiltValue>],
    stack: &mut Vec<SyntaxStep>,
    context: &mut Context,
) -> Result<()> {
    let classification = match nodes.get(index) {
        Some(Some(node)) => match &node.shape {
            SyntaxShape::Number(_)
            | SyntaxShape::Constant
            | SyntaxShape::Undefined
            | SyntaxShape::Symbol
            | SyntaxShape::Truth(_) => Some(None),
            SyntaxShape::Piecewise {
                condition,
                then_branch,
                else_branch,
            } => Some(Some((node.range, *condition, *then_branch, *else_branch))),
            SyntaxShape::Literal(_) => {
                let message =
                    "a truth value, a string or a collection is no operand of an expression";
                return Err(not_a_term(node.range, message, context));
            }
            SyntaxShape::UserCall { .. } => {
                let message = "a call of a user function has no term";
                return Err(not_a_term(node.range, message, context));
            }
            _ => None,
        },
        _ => return Err(missing_node(whole)),
    };
    match classification {
        Some(None) => {
            let node = take_node(nodes, index, whole)?;
            let range = node.range;
            let built = build_syntax_leaf(source, node, context)?;
            store_val(vals, index, built, range)
        }
        Some(Some((range, condition, then_branch, else_branch))) => {
            let _ = take_node(nodes, index, whole)?;
            check_child(condition, index, range)?;
            check_child(then_branch, index, range)?;
            check_child(else_branch, index, range)?;
            stack.push(SyntaxStep::PiecewiseBranch {
                index,
                range,
                condition,
                then_branch,
                else_branch,
                opaque,
            });
            stack.push(SyntaxStep::Eval {
                index: condition,
                opaque,
            });
            Ok(())
        }
        None => {
            stack.push(SyntaxStep::Finish(index));
            match nodes.get(index) {
                Some(Some(node)) => push_syntax_children(node, index, opaque, stack),
                _ => Err(missing_node(whole)),
            }
        }
    }
}

/// The error of the literal or the call of a user function at `range`, which
/// the function value reaches: the failure of the charge of its node, as
/// `undefined` has, or `Fault(Unsupported)`.
fn not_a_term(range: SyntaxRange, message: &str, context: &mut Context) -> Error {
    match context.charge_at(BUILD_CHARGE, range.span()) {
        Ok(()) => Error::new(FaultKind::Unsupported, range.span(), message),
        Err(error) => error,
    }
}

/// Builds a leaf syntax node (`Number`, `Constant`, `Undefined`, `Symbol`, `Truth`).
fn build_syntax_leaf(source: &str, node: SyntaxNode, context: &mut Context) -> Result<BuiltValue> {
    let range = node.range;
    match node.shape {
        SyntaxShape::Number(value) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let term = spanned(Term::number(value, context), range)?;
            let condition = spanned(Term::truth(true, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            })
        }
        SyntaxShape::Constant => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let name = text_at(source, range)?;
            #[cfg(test)]
            let () = call_registry_counters::record_term_constant();
            let term = spanned(Term::constant(name, context), range)?;
            let condition = spanned(Term::truth(true, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            })
        }
        SyntaxShape::Undefined => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            Err(Error::new(
                FaultKind::OutsideDomain,
                range.span(),
                "`undefined` has no value",
            ))
        }
        SyntaxShape::Symbol => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let name = text_at(source, range)?;
            let term = spanned(Term::symbol(name, context), range)?;
            let condition = spanned(Term::truth(true, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            })
        }
        SyntaxShape::Truth(value) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let term = spanned(Term::truth(value, context), range)?;
            let condition = spanned(Term::truth(true, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            })
        }
        _ => Err(missing_node(range)),
    }
}

/// Pushes child `Eval` steps in reverse order so children evaluate left to right.
fn push_syntax_children(
    node: &SyntaxNode,
    parent: usize,
    opaque: bool,
    stack: &mut Vec<SyntaxStep>,
) -> Result<()> {
    let range = node.range;
    match &node.shape {
        SyntaxShape::Negate(op)
        | SyntaxShape::Reciprocal(op)
        | SyntaxShape::Predicate { operand: op, .. }
        | SyntaxShape::Not(op) => {
            check_child(*op, parent, range)?;
            stack.push(SyntaxStep::Eval { index: *op, opaque });
            Ok(())
        }
        SyntaxShape::Defined(op) => {
            check_child(*op, parent, range)?;
            stack.push(SyntaxStep::Eval {
                index: *op,
                opaque: true,
            });
            Ok(())
        }
        SyntaxShape::Power { base, exponent, .. } => {
            check_child(*base, parent, range)?;
            check_child(*exponent, parent, range)?;
            stack.push(SyntaxStep::Eval {
                index: *exponent,
                opaque,
            });
            stack.push(SyntaxStep::Eval {
                index: *base,
                opaque,
            });
            Ok(())
        }
        SyntaxShape::Derivative { expr, order, .. } => {
            check_child(*expr, parent, range)?;
            check_child(*order, parent, range)?;
            stack.push(SyntaxStep::Eval {
                index: *order,
                opaque,
            });
            stack.push(SyntaxStep::Eval {
                index: *expr,
                opaque: true,
            });
            Ok(())
        }
        SyntaxShape::RealRoot { polynomial, index }
        | SyntaxShape::ComplexRoot { polynomial, index } => {
            check_child(*polynomial, parent, range)?;
            check_child(*index, parent, range)?;
            stack.push(SyntaxStep::Eval {
                index: *index,
                opaque,
            });
            stack.push(SyntaxStep::Eval {
                index: *polynomial,
                opaque: true,
            });
            Ok(())
        }
        SyntaxShape::Comparison { left, right, .. } => {
            check_child(*left, parent, range)?;
            check_child(*right, parent, range)?;
            stack.push(SyntaxStep::Eval {
                index: *right,
                opaque,
            });
            stack.push(SyntaxStep::Eval {
                index: *left,
                opaque,
            });
            Ok(())
        }
        SyntaxShape::Sum(operands) | SyntaxShape::Product(operands) => {
            for op in operands.iter().rev() {
                check_child(op.node, parent, range)?;
                stack.push(SyntaxStep::Eval {
                    index: op.node,
                    opaque,
                });
            }
            Ok(())
        }
        SyntaxShape::Call { arguments, .. }
        | SyntaxShape::And(arguments)
        | SyntaxShape::Or(arguments) => {
            for &arg in arguments.iter().rev() {
                check_child(arg, parent, range)?;
                stack.push(SyntaxStep::Eval { index: arg, opaque });
            }
            Ok(())
        }
        SyntaxShape::Substitute { target, bindings } => {
            check_child(*target, parent, range)?;
            for binding in bindings.iter().rev() {
                check_child(binding.value, parent, range)?;
                stack.push(SyntaxStep::Eval {
                    index: binding.value,
                    opaque,
                });
            }
            stack.push(SyntaxStep::Eval {
                index: *target,
                opaque: true,
            });
            Ok(())
        }
        SyntaxShape::Number(_)
        | SyntaxShape::Constant
        | SyntaxShape::Undefined
        | SyntaxShape::Symbol
        | SyntaxShape::Truth(_)
        | SyntaxShape::Piecewise { .. }
        | SyntaxShape::UserCall { .. }
        | SyntaxShape::Literal(_) => Err(missing_node(range)),
    }
}

/// Dispatches `piecewise(c, a, b)` after `c` has been evaluated.
#[expect(
    clippy::too_many_arguments,
    reason = "syntax builder dispatch carries node indices, opacity, and explicit stack slices"
)]
fn dispatch_syntax_piecewise(
    index: usize,
    range: SyntaxRange,
    condition: usize,
    then_branch: usize,
    else_branch: usize,
    opaque: bool,
    nodes: &[Option<SyntaxNode>],
    vals: &[Option<BuiltValue>],
    stack: &mut Vec<SyntaxStep>,
    context: &mut Context,
) -> Result<()> {
    let cond_truth = match vals.get(condition) {
        Some(Some(val)) => domain::is_truth(&val.term),
        _ => return Err(missing_operand(range)),
    };
    match cond_truth {
        Some(true) => {
            stack.push(SyntaxStep::PiecewiseSelected {
                index,
                range,
                condition,
                selected: then_branch,
            });
            stack.push(SyntaxStep::Eval {
                index: then_branch,
                opaque,
            });
            Ok(())
        }
        Some(false) => {
            stack.push(SyntaxStep::PiecewiseSelected {
                index,
                range,
                condition,
                selected: else_branch,
            });
            stack.push(SyntaxStep::Eval {
                index: else_branch,
                opaque,
            });
            Ok(())
        }
        None => {
            let then_undef = undefined_node_range(nodes, then_branch);
            let else_undef = undefined_node_range(nodes, else_branch);
            match (then_undef, else_undef) {
                (Some(then_range), Some(else_range)) => {
                    context.charge_at(BUILD_CHARGE, then_range.span())?;
                    context.charge_at(BUILD_CHARGE, else_range.span())?;
                    Err(Error::new(
                        FaultKind::OutsideDomain,
                        range.span(),
                        "both branches of `piecewise` are undefined",
                    ))
                }
                (Some(_), None) => {
                    stack.push(SyntaxStep::PiecewiseSingleUndefined {
                        index,
                        range,
                        condition,
                        branch: else_branch,
                        negate_cond: true,
                    });
                    stack.push(SyntaxStep::Eval {
                        index: else_branch,
                        opaque,
                    });
                    Ok(())
                }
                (None, Some(_)) => {
                    stack.push(SyntaxStep::PiecewiseSingleUndefined {
                        index,
                        range,
                        condition,
                        branch: then_branch,
                        negate_cond: false,
                    });
                    stack.push(SyntaxStep::Eval {
                        index: then_branch,
                        opaque,
                    });
                    Ok(())
                }
                (None, None) => {
                    stack.push(SyntaxStep::PiecewiseBoth {
                        index,
                        range,
                        condition,
                        then_branch,
                        else_branch,
                        opaque,
                    });
                    stack.push(SyntaxStep::Eval {
                        index: else_branch,
                        opaque,
                    });
                    stack.push(SyntaxStep::Eval {
                        index: then_branch,
                        opaque,
                    });
                    Ok(())
                }
            }
        }
    }
}

/// Returns `Some(node.range)` if `nodes[index]` is `SyntaxShape::Undefined`.
fn undefined_node_range(nodes: &[Option<SyntaxNode>], index: usize) -> Option<SyntaxRange> {
    match nodes.get(index) {
        Some(Some(SyntaxNode {
            shape: SyntaxShape::Undefined,
            range,
        })) => Some(*range),
        _ => None,
    }
}

/// Finishes a composite syntax node whose children are stored in `vals`. Those
/// `in_defined` have only the conditions of stored function values: a function, a
/// `derivative` and a `substitute` add none, and a `defined` is false where that of
/// its operand is not true.
fn finish_syntax_node(
    source: &str,
    node: SyntaxNode,
    in_defined: bool,
    vals: &mut [Option<BuiltValue>],
    context: &mut Context,
) -> Result<BuiltValue> {
    let range = node.range;
    match node.shape {
        SyntaxShape::Negate(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let op = take_val(vals, operand, range)?;
            let term = spanned(op.term.negate(context), range)?;
            Ok(BuiltValue {
                term,
                condition: op.condition,
                had_undefined_branch: op.had_undefined_branch,
            })
        }
        SyntaxShape::Reciprocal(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let op = take_val(vals, operand, range)?;
            let term = spanned(op.term.power(-1, context), range)?;
            Ok(BuiltValue {
                term,
                condition: op.condition,
                had_undefined_branch: op.had_undefined_branch,
            })
        }
        SyntaxShape::Power {
            base,
            exponent,
            exponent_range,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let base_val = take_val(vals, base, range)?;
            let exp_val = take_val(vals, exponent, range)?;
            let exp = exponent_value(&exp_val.term, exponent_range, context)?;
            let term = spanned(base_val.term.power(exp, context), range)?;
            let condition = spanned(
                domain::conjoin(&[base_val.condition, exp_val.condition], context),
                range,
            )?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: base_val.had_undefined_branch || exp_val.had_undefined_branch,
            })
        }
        SyntaxShape::Sum(operands) => {
            let (terms, conds, had_undef) = take_chain(&operands, vals, context)?;
            let term = spanned(Term::sum(&terms, context), range)?;
            let condition = spanned(domain::conjoin(&conds, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: had_undef,
            })
        }
        SyntaxShape::Product(operands) => {
            let (terms, conds, had_undef) = take_chain(&operands, vals, context)?;
            let term = spanned(Term::product(&terms, context), range)?;
            let condition = spanned(domain::conjoin(&conds, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: had_undef,
            })
        }
        SyntaxShape::Call { head, arguments } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let (arg_terms, mut conds, had_undef) = take_val_list(&arguments, vals, range)?;
            let name = text_at(source, head)?;
            let id = registry::resolve(name.as_bytes(), head.span())?;
            let record = registry::record(id);
            #[cfg(test)]
            let () = call_registry_counters::record_registry_record();
            #[cfg(test)]
            let () = call_registry_counters::record_term_call();
            let term = spanned(Term::call(name, &arg_terms, context), range)?;
            let call_cond = spanned(domain::call_domain(id, &record, &arg_terms, context), range)?;
            if domain::is_truth(&call_cond) == Some(false) {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "function call is outside its domain",
                ));
            }
            if !in_defined {
                conds.push(call_cond);
            }
            let condition = spanned(domain::conjoin(&conds, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: had_undef,
            })
        }
        SyntaxShape::Derivative {
            expr,
            variable,
            order,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let expr_val = take_val(vals, expr, range)?;
            let order_val = take_val(vals, order, range)?;
            let var_name = text_at(source, variable)?;
            let term = spanned(
                Term::derivative(&expr_val.term, var_name, &order_val.term, context),
                range,
            )?;
            let is_zero_order = order_val.term.as_number().is_some_and(Rational::is_zero);
            if !is_zero_order {
                if expr_val.had_undefined_branch {
                    return Err(Error::new(
                        FaultKind::OutsideDomain,
                        range.span(),
                        "derivative operand contains an undefined branch",
                    ));
                }
                let mut conds = vec![order_val.condition];
                if !in_defined {
                    conds.insert(0, spanned(Term::defined(&term, context), range)?);
                }
                let condition = spanned(domain::conjoin(&conds, context), range)?;
                Ok(BuiltValue {
                    term,
                    condition,
                    had_undefined_branch: order_val.had_undefined_branch,
                })
            } else {
                let condition = spanned(
                    domain::conjoin(&[expr_val.condition, order_val.condition], context),
                    range,
                )?;
                Ok(BuiltValue {
                    term,
                    condition,
                    had_undefined_branch: expr_val.had_undefined_branch
                        || order_val.had_undefined_branch,
                })
            }
        }
        SyntaxShape::Substitute { target, bindings } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let target_val = take_val(vals, target, range)?;
            let (pairs, mut conds, rhs_undef) = take_syntax_bindings(source, &bindings, vals)?;
            let term = spanned(Term::substitute(&target_val.term, &pairs, context), range)?;
            if target_val.had_undefined_branch {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "substitute target contains an undefined branch",
                ));
            }
            if !in_defined {
                conds.insert(0, spanned(Term::defined(&term, context), range)?);
            }
            let condition = spanned(domain::conjoin(&conds, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: rhs_undef,
            })
        }
        SyntaxShape::RealRoot { polynomial, index } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let poly_val = take_val(vals, polynomial, range)?;
            let index_val = take_val(vals, index, range)?;
            if poly_val.had_undefined_branch || domain::is_truth(&poly_val.condition) != Some(true)
            {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "algebraic root polynomial must be a total univariate rational polynomial",
                ));
            }
            let term =
                crate::syntax::build_real_root(&poly_val.term, &index_val.term, range, context)?;
            Ok(BuiltValue {
                term,
                condition: index_val.condition,
                had_undefined_branch: index_val.had_undefined_branch,
            })
        }
        SyntaxShape::ComplexRoot { polynomial, index } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let poly_val = take_val(vals, polynomial, range)?;
            let index_val = take_val(vals, index, range)?;
            if poly_val.had_undefined_branch || domain::is_truth(&poly_val.condition) != Some(true)
            {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "algebraic root polynomial must be a total univariate rational polynomial",
                ));
            }
            let term =
                crate::syntax::build_complex_root(&poly_val.term, &index_val.term, range, context)?;
            Ok(BuiltValue {
                term,
                condition: index_val.condition,
                had_undefined_branch: index_val.had_undefined_branch,
            })
        }
        SyntaxShape::Comparison {
            relation,
            left,
            right,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let l = take_val(vals, left, range)?;
            let r = take_val(vals, right, range)?;
            let term = spanned(Term::comparison(relation, &l.term, &r.term, context), range)?;
            let condition = spanned(domain::conjoin(&[l.condition, r.condition], context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: l.had_undefined_branch || r.had_undefined_branch,
            })
        }
        SyntaxShape::Predicate { property, operand } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let op = take_val(vals, operand, range)?;
            let prop_name = text_at(source, property)?;
            let term = spanned(Term::property(prop_name, &op.term, context), range)?;
            Ok(BuiltValue {
                term,
                condition: op.condition,
                had_undefined_branch: op.had_undefined_branch,
            })
        }
        SyntaxShape::Defined(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let op = take_val(vals, operand, range)?;
            if op.had_undefined_branch {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "`defined` operand contains an undefined branch",
                ));
            }
            let mut term = spanned(Term::defined(&op.term, context), range)?;
            if in_defined {
                term = spanned(defined_where(term, &op.condition, context), range)?;
            }
            let condition = spanned(Term::truth(true, context), range)?;
            Ok(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            })
        }
        SyntaxShape::Not(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let op = take_val(vals, operand, range)?;
            let term = spanned(Term::not(&op.term, context), range)?;
            Ok(BuiltValue {
                term,
                condition: op.condition,
                had_undefined_branch: op.had_undefined_branch,
            })
        }
        SyntaxShape::And(operands) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let ops = take_built_list(&operands, vals, range)?;
            spanned(build_connective(true, ops, context), range)
        }
        SyntaxShape::Or(operands) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let ops = take_built_list(&operands, vals, range)?;
            spanned(build_connective(false, ops, context), range)
        }
        SyntaxShape::Number(_)
        | SyntaxShape::Constant
        | SyntaxShape::Undefined
        | SyntaxShape::Symbol
        | SyntaxShape::Truth(_)
        | SyntaxShape::Piecewise { .. }
        | SyntaxShape::UserCall { .. }
        | SyntaxShape::Literal(_) => Err(missing_node(range)),
    }
}

/// Combines `piecewise(c, a, b)` when both branches are non-`undefined` values.
fn combine_piecewise_both(
    cond_val: BuiltValue,
    then_val: BuiltValue,
    else_val: BuiltValue,
    collapse_equal: bool,
    context: &mut Context,
) -> Result<BuiltValue> {
    let branch_cond = domain::combine_piecewise_condition(
        &cond_val.condition,
        &cond_val.term,
        &then_val.condition,
        &else_val.condition,
        context,
    )?;
    let had_undef = cond_val.had_undefined_branch
        || then_val.had_undefined_branch
        || else_val.had_undefined_branch;
    if collapse_equal && then_val.term.equals(&else_val.term, context)? {
        let mut parts = domain::strict_neg_base_conds(&cond_val.term, context)?;
        parts.push(branch_cond);
        let condition = domain::conjoin(&parts, context)?;
        Ok(BuiltValue {
            term: then_val.term,
            condition,
            had_undefined_branch: had_undef,
        })
    } else {
        let term = Term::piecewise(&cond_val.term, &then_val.term, &else_val.term, context)?;
        Ok(BuiltValue {
            term,
            condition: branch_cond,
            had_undefined_branch: had_undef,
        })
    }
}

/// Builds `and(ops)` (`is_and == true`) or `or(ops)` (`is_and == false`) with
/// strong Kleene definedness tracking.
fn build_connective(
    is_and: bool,
    ops: Vec<BuiltValue>,
    context: &mut Context,
) -> Result<BuiltValue> {
    let terms: Vec<Term> = ops.iter().map(|op| op.term.clone()).collect();
    let combined = if is_and {
        Term::and(&terms, context)?
    } else {
        Term::or(&terms, context)?
    };
    let absorbing = !is_and;
    if domain::is_truth(&combined) == Some(absorbing) {
        let condition = Term::truth(true, context)?;
        return Ok(BuiltValue {
            term: combined,
            condition,
            had_undefined_branch: false,
        });
    }
    let mut all_true = true;
    let mut any_undef = false;
    for op in &ops {
        context.charge(1)?;
        if domain::is_truth(&op.condition) != Some(true) {
            all_true = false;
        }
        if op.had_undefined_branch {
            any_undef = true;
        }
    }
    if all_true {
        let condition = Term::truth(true, context)?;
        return Ok(BuiltValue {
            term: combined,
            condition,
            had_undefined_branch: any_undef,
        });
    }
    let mut disjuncts = Vec::with_capacity(ops.len().saturating_add(1));
    let mut all_conds = Vec::with_capacity(ops.len());
    for op in ops {
        let guard = if is_and {
            Term::not(&op.term, context)?
        } else {
            op.term
        };
        disjuncts.push(Term::and(&[guard, op.condition.clone()], context)?);
        all_conds.push(op.condition);
    }
    disjuncts.push(domain::conjoin(&all_conds, context)?);
    let condition = Term::or(&disjuncts, context)?;
    Ok(BuiltValue {
        term: combined,
        condition,
        had_undefined_branch: any_undef,
    })
}

/// Extracts an integer constant exponent, matching `src/syntax/build.rs`.
fn exponent_value(exponent: &Term, range: SyntaxRange, context: &Context) -> Result<i64> {
    match exponent.as_number() {
        Some(value) if value.is_integer() => spanned(
            integer_exponent(value.numerator(), range.span(), context),
            range,
        ),
        _ => Err(Error::new(
            FaultKind::NonIntegerExponent,
            range.span(),
            "an exponent is an integer constant",
        )),
    }
}

/// Takes chain operands for `Sum`/`Product`, charging `+` and `*` nodes.
fn take_chain(
    operands: &[SyntaxOperand],
    vals: &mut [Option<BuiltValue>],
    context: &mut Context,
) -> Result<(Vec<Term>, Vec<Term>, bool)> {
    let mut terms = Vec::with_capacity(operands.len());
    let mut conds = Vec::with_capacity(operands.len());
    let mut had_undef = false;
    for operand in operands {
        if matches!(
            operand.operator,
            SyntaxOperator::Add | SyntaxOperator::Multiply
        ) {
            context.charge_at(BUILD_CHARGE, operand.range.span())?;
        }
        let val = take_val(vals, operand.node, operand.range)?;
        had_undef = had_undef || val.had_undefined_branch;
        terms.push(val.term);
        conds.push(val.condition);
    }
    Ok((terms, conds, had_undef))
}

/// Takes `(terms, conds, had_undef)` for a list of child node indices.
fn take_val_list(
    indices: &[usize],
    vals: &mut [Option<BuiltValue>],
    range: SyntaxRange,
) -> Result<(Vec<Term>, Vec<Term>, bool)> {
    let mut terms = Vec::with_capacity(indices.len());
    let mut conds = Vec::with_capacity(indices.len());
    let mut had_undef = false;
    for &idx in indices {
        let val = take_val(vals, idx, range)?;
        had_undef = had_undef || val.had_undefined_branch;
        terms.push(val.term);
        conds.push(val.condition);
    }
    Ok((terms, conds, had_undef))
}

/// Takes `Vec<BuiltValue>` for a list of child node indices.
fn take_built_list(
    indices: &[usize],
    vals: &mut [Option<BuiltValue>],
    range: SyntaxRange,
) -> Result<Vec<BuiltValue>> {
    let mut list = Vec::with_capacity(indices.len());
    for &idx in indices {
        list.push(take_val(vals, idx, range)?);
    }
    Ok(list)
}

/// Takes `(name, term)` pairs and RHS conditions for `substitute` bindings.
#[expect(
    clippy::type_complexity,
    reason = "returns binding pairs, RHS domain conditions, and undefined-branch flag together"
)]
fn take_syntax_bindings<'a>(
    source: &'a str,
    bindings: &[SyntaxBindingNode],
    vals: &mut [Option<BuiltValue>],
) -> Result<(Vec<(&'a str, Term)>, Vec<Term>, bool)> {
    let mut pairs = Vec::with_capacity(bindings.len());
    let mut conds = Vec::with_capacity(bindings.len());
    let mut had_undef = false;
    for binding in bindings {
        let name = text_at(source, binding.name)?;
        let val = take_val(vals, binding.value, binding.range)?;
        had_undef = had_undef || val.had_undefined_branch;
        pairs.push((name, val.term));
        conds.push(val.condition);
    }
    Ok((pairs, conds, had_undef))
}

// ---------------------------------------------------------------------------
// Iterative builder from an existing canonical Term

/// One step on the explicit heap stack of [`build_from_term`].
enum TermStep<'a> {
    Visit(&'a Term, bool),
    FinishPower(i64),
    FinishProduct {
        coeff: &'a Rational,
        count: usize,
    },
    FinishSum {
        constant: &'a Rational,
        coeffs: &'a [Rational],
    },
    FinishRegisteredCall {
        id: FunctionId,
        record: FunctionRecord,
        name: &'a str,
        arity: usize,
    },
    PiecewiseAfterCond {
        then_branch: &'a Term,
        else_branch: &'a Term,
        opaque: bool,
    },
    PiecewiseSelected,
    PiecewiseBoth {
        opaque: bool,
    },
    FinishDerivative {
        variable: &'a str,
    },
    FinishSubstitute {
        names: Vec<&'a str>,
    },
    FinishComparison(Relation),
    FinishPredicate(&'a str),
    FinishDefined,
    FinishNot,
    FinishConnective {
        is_and: bool,
        count: usize,
    },
}

/// Builds a [`FunctionValue`] from an existing canonical value [`Term`].
pub(super) fn build_from_term(
    term: &Term,
    assumptions: Assumptions,
    context: &mut Context,
) -> Result<FunctionValue> {
    let root = term_value(term, false, false, context)?;
    let (clean_term, witness_cond) = witness::remove_negative_exponents(&root.term, context)?;
    let final_cond = domain::conjoin(&[root.condition, witness_cond], context)?;
    FunctionValue::separated(clean_term, final_cond, assumptions, context)
}

/// The value of `term` with its negative powers, `opaque` as its node is, and
/// `bare`, which is for an operand of `defined`, without its condition.
fn term_value(term: &Term, opaque: bool, bare: bool, context: &mut Context) -> Result<BuiltValue> {
    let mut stack = vec![TermStep::Visit(term, opaque)];
    let mut values: Vec<BuiltValue> = Vec::new();

    while let Some(step) = stack.pop() {
        run_term_step(step, &mut stack, &mut values, context)?;
    }

    if values.len() != 1 {
        return Err(domain::internal(
            "term builder ended without a single root value",
        ));
    }
    let root = values.pop();
    let mut root = root.ok_or_else(|| domain::internal("missing root value in term builder"))?;
    if bare {
        root.condition = Term::truth(true, context)?;
    }
    Ok(root)
}

/// Executes one step of the canonical-term builder stack.
fn run_term_step<'a>(
    step: TermStep<'a>,
    stack: &mut Vec<TermStep<'a>>,
    values: &mut Vec<BuiltValue>,
    context: &mut Context,
) -> Result<()> {
    match step {
        TermStep::Visit(node, opaque) => {
            context.charge(BUILD_CHARGE)?;
            visit_canonical_term(node, opaque, stack, values, context)
        }
        TermStep::FinishPower(exp) => {
            let base = pop_built(values)?;
            let term = base.term.power(exp, context)?;
            values.push(BuiltValue {
                term,
                condition: base.condition,
                had_undefined_branch: base.had_undefined_branch,
            });
            Ok(())
        }
        TermStep::FinishProduct { coeff, count } => {
            let items = pop_built_n(values, count)?;
            let mut factors = Vec::with_capacity(count.saturating_add(1));
            let mut conds = Vec::with_capacity(count);
            if *coeff != Rational::from(1_i64) {
                factors.push(Term::number(coeff.clone(), context)?);
            }
            for item in items {
                factors.push(item.term);
                conds.push(item.condition);
            }
            let term = Term::product(&factors, context)?;
            let condition = domain::conjoin(&conds, context)?;
            values.push(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishSum { constant, coeffs } => {
            let items = pop_built_n(values, coeffs.len())?;
            let mut summands = Vec::with_capacity(coeffs.len().saturating_add(1));
            let mut conds = Vec::with_capacity(coeffs.len());
            if !constant.is_zero() {
                summands.push(Term::number(constant.clone(), context)?);
            }
            for (c, item) in coeffs.iter().zip(items) {
                context.charge(BUILD_CHARGE)?;
                conds.push(item.condition);
                if c.is_zero() {
                    let zero = Term::number(Rational::from(0_i64), context)?;
                    summands.push(Term::product(&[zero, item.term], context)?);
                } else if *c == Rational::from(1_i64) {
                    summands.push(item.term);
                } else {
                    let num = Term::number(c.clone(), context)?;
                    summands.push(Term::product(&[num, item.term], context)?);
                }
            }
            let term = Term::sum(&summands, context)?;
            let condition = domain::conjoin(&conds, context)?;
            values.push(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishRegisteredCall {
            id,
            record,
            name,
            arity,
        } => {
            let items = pop_built_n(values, arity)?;
            let mut args = Vec::with_capacity(arity);
            let mut conds = Vec::with_capacity(arity.saturating_add(1));
            for item in items {
                args.push(item.term);
                conds.push(item.condition);
            }
            #[cfg(test)]
            let () = call_registry_counters::record_term_call();
            let term = Term::call(name, &args, context)?;
            let call_cond = domain::call_domain(id, &record, &args, context)?;
            if domain::is_truth(&call_cond) == Some(false) {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "function call is outside its domain",
                ));
            }
            conds.push(call_cond);
            let condition = domain::conjoin(&conds, context)?;
            values.push(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::PiecewiseAfterCond {
            then_branch,
            else_branch,
            opaque,
        } => {
            let Some(cond_val) = values.last() else {
                return Err(domain::internal(
                    "missing piecewise condition on term stack",
                ));
            };
            match domain::is_truth(&cond_val.term) {
                Some(true) => {
                    stack.push(TermStep::PiecewiseSelected);
                    stack.push(TermStep::Visit(then_branch, opaque));
                }
                Some(false) => {
                    stack.push(TermStep::PiecewiseSelected);
                    stack.push(TermStep::Visit(else_branch, opaque));
                }
                None => {
                    stack.push(TermStep::PiecewiseBoth { opaque });
                    stack.push(TermStep::Visit(else_branch, opaque));
                    stack.push(TermStep::Visit(then_branch, opaque));
                }
            }
            Ok(())
        }
        TermStep::PiecewiseSelected => {
            let sel = pop_built(values)?;
            let cond_val = pop_built(values)?;
            let condition = domain::conjoin(&[cond_val.condition, sel.condition], context)?;
            values.push(BuiltValue {
                term: sel.term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::PiecewiseBoth { opaque } => {
            let else_val = pop_built(values)?;
            let then_val = pop_built(values)?;
            let cond_val = pop_built(values)?;
            let built = combine_piecewise_both(cond_val, then_val, else_val, !opaque, context)?;
            values.push(built);
            Ok(())
        }
        TermStep::FinishDerivative { variable } => {
            let order_val = pop_built(values)?;
            let expr_val = pop_built(values)?;
            let term = Term::derivative(&expr_val.term, variable, &order_val.term, context)?;
            let is_zero_order = order_val.term.as_number().is_some_and(Rational::is_zero);
            let condition = if !is_zero_order {
                let def = Term::defined(&term, context)?;
                domain::conjoin(&[def, order_val.condition], context)?
            } else {
                domain::conjoin(&[expr_val.condition, order_val.condition], context)?
            };
            values.push(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishSubstitute { names } => {
            let rhs_vals = pop_built_n(values, names.len())?;
            let target_val = pop_built(values)?;
            let mut pairs = Vec::with_capacity(names.len());
            let mut rhs_conds = Vec::with_capacity(names.len().saturating_add(1));
            for (name, val) in names.into_iter().zip(rhs_vals) {
                pairs.push((name, val.term));
                rhs_conds.push(val.condition);
            }
            let term = Term::substitute(&target_val.term, &pairs, context)?;
            let def = Term::defined(&term, context)?;
            let mut all_conds = Vec::with_capacity(rhs_conds.len().saturating_add(1));
            all_conds.push(def);
            all_conds.extend(rhs_conds);
            let condition = domain::conjoin(&all_conds, context)?;
            values.push(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishComparison(relation) => {
            let r = pop_built(values)?;
            let l = pop_built(values)?;
            let term = Term::comparison(relation, &l.term, &r.term, context)?;
            let condition = domain::conjoin(&[l.condition, r.condition], context)?;
            values.push(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishPredicate(prop) => {
            let op = pop_built(values)?;
            let term = Term::property(prop, &op.term, context)?;
            values.push(BuiltValue {
                term,
                condition: op.condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishDefined => {
            let op = pop_built(values)?;
            let term = Term::defined(&op.term, context)?;
            let condition = Term::truth(true, context)?;
            values.push(BuiltValue {
                term,
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishNot => {
            let op = pop_built(values)?;
            let term = Term::not(&op.term, context)?;
            values.push(BuiltValue {
                term,
                condition: op.condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermStep::FinishConnective { is_and, count } => {
            let ops = pop_built_n(values, count)?;
            let built = build_connective(is_and, ops, context)?;
            values.push(built);
            Ok(())
        }
    }
}

/// Dispatches one canonical [`Term`] node onto `stack` or `values`.
fn visit_canonical_term<'a>(
    node: &'a Term,
    opaque: bool,
    stack: &mut Vec<TermStep<'a>>,
    values: &mut Vec<BuiltValue>,
    context: &mut Context,
) -> Result<()> {
    match node.kind() {
        TermKind::Number | TermKind::Constant | TermKind::Symbol => {
            let condition = Term::truth(true, context)?;
            values.push(BuiltValue {
                term: node.clone(),
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        TermKind::Power => {
            let Some((base, exp)) = node.as_power() else {
                return Err(domain::internal("power term without base and exponent"));
            };
            stack.push(TermStep::FinishPower(exp));
            stack.push(TermStep::Visit(base, opaque));
            Ok(())
        }
        TermKind::Product => {
            let Some((coeff, factors)) = node.as_product() else {
                return Err(domain::internal("product term without parts"));
            };
            stack.push(TermStep::FinishProduct {
                coeff,
                count: factors.len(),
            });
            for factor in factors.iter().rev() {
                stack.push(TermStep::Visit(factor, opaque));
            }
            Ok(())
        }
        TermKind::Sum => {
            let Some((constant, coeffs, cores)) = node.as_sum() else {
                return Err(domain::internal("sum term without parts"));
            };
            if coeffs.len() != cores.len() {
                return Err(domain::internal(
                    "sum coefficients and cores differ in length",
                ));
            }
            stack.push(TermStep::FinishSum { constant, coeffs });
            for core in cores.iter().rev() {
                stack.push(TermStep::Visit(core, opaque));
            }
            Ok(())
        }
        TermKind::Call => visit_canonical_call(node, opaque, stack),
        TermKind::Condition => visit_canonical_condition(node, opaque, stack, values, context),
    }
}

/// Dispatches a canonical `Call` node (`Registered` or `Formal`).
fn visit_canonical_call<'a>(
    node: &'a Term,
    opaque: bool,
    stack: &mut Vec<TermStep<'a>>,
) -> Result<()> {
    match node.call_class() {
        Some(CallClass::Registered) => {
            let Some(name) = node.as_call() else {
                return Err(domain::internal("call term without head name"));
            };
            let id = registry::resolve(name.as_bytes(), None)?;
            let record = registry::record(id);
            #[cfg(test)]
            let () = call_registry_counters::record_registry_record();
            let args = node.children();
            stack.push(TermStep::FinishRegisteredCall {
                id,
                record,
                name,
                arity: args.len(),
            });
            for arg in args.iter().rev() {
                stack.push(TermStep::Visit(arg, opaque));
            }
            Ok(())
        }
        Some(CallClass::Formal) => {
            if node.as_call() == Some("piecewise") && node.children().len() == 3 {
                let children = node.children();
                stack.push(TermStep::PiecewiseAfterCond {
                    then_branch: &children[1],
                    else_branch: &children[2],
                    opaque,
                });
                stack.push(TermStep::Visit(&children[0], opaque));
                return Ok(());
            }
            if let Some((expr, variable, order)) = node.as_derivative() {
                stack.push(TermStep::FinishDerivative { variable });
                stack.push(TermStep::Visit(order, opaque));
                stack.push(TermStep::Visit(expr, true));
                return Ok(());
            }
            if let Some(target) = node.as_substitute_target()
                && let Some(count) = node.substitute_binding_count()
            {
                let mut names = Vec::with_capacity(count);
                let mut rhs_terms = Vec::with_capacity(count);
                for idx in 0..count {
                    let Some((name, val)) = node.substitute_binding(idx) else {
                        return Err(domain::internal("missing substitute binding"));
                    };
                    names.push(name);
                    rhs_terms.push(val);
                }
                stack.push(TermStep::FinishSubstitute { names });
                for val in rhs_terms.into_iter().rev() {
                    stack.push(TermStep::Visit(val, opaque));
                }
                stack.push(TermStep::Visit(target, true));
                return Ok(());
            }
            Err(domain::internal("unknown formal call shape"))
        }
        _ => Err(domain::internal("call term without call class")),
    }
}

/// Dispatches a canonical condition node (reached via `piecewise` conditions).
fn visit_canonical_condition<'a>(
    node: &'a Term,
    opaque: bool,
    stack: &mut Vec<TermStep<'a>>,
    values: &mut Vec<BuiltValue>,
    context: &mut Context,
) -> Result<()> {
    let Some((shape, children)) = node.as_condition() else {
        return Err(domain::internal("condition term without shape"));
    };
    match shape {
        CondShape::Truth(_) => {
            let condition = Term::truth(true, context)?;
            values.push(BuiltValue {
                term: node.clone(),
                condition,
                had_undefined_branch: false,
            });
            Ok(())
        }
        CondShape::Comparison(relation) => {
            if children.len() != 2 {
                return Err(domain::internal(
                    "comparison condition does not have 2 children",
                ));
            }
            stack.push(TermStep::FinishComparison(*relation));
            stack.push(TermStep::Visit(&children[1], opaque));
            stack.push(TermStep::Visit(&children[0], opaque));
            Ok(())
        }
        CondShape::Predicate(prop) => {
            if children.len() != 1 {
                return Err(domain::internal(
                    "predicate condition does not have 1 child",
                ));
            }
            stack.push(TermStep::FinishPredicate(prop.as_str()));
            stack.push(TermStep::Visit(&children[0], opaque));
            Ok(())
        }
        CondShape::Defined => {
            if children.len() != 1 {
                return Err(domain::internal("defined condition does not have 1 child"));
            }
            stack.push(TermStep::FinishDefined);
            stack.push(TermStep::Visit(&children[0], true));
            Ok(())
        }
        CondShape::Not => {
            if children.len() != 1 {
                return Err(domain::internal("not condition does not have 1 child"));
            }
            stack.push(TermStep::FinishNot);
            stack.push(TermStep::Visit(&children[0], opaque));
            Ok(())
        }
        CondShape::And => {
            stack.push(TermStep::FinishConnective {
                is_and: true,
                count: children.len(),
            });
            for child in children.iter().rev() {
                stack.push(TermStep::Visit(child, opaque));
            }
            Ok(())
        }
        CondShape::Or => {
            stack.push(TermStep::FinishConnective {
                is_and: false,
                count: children.len(),
            });
            for child in children.iter().rev() {
                stack.push(TermStep::Visit(child, opaque));
            }
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// Stack and slot helpers

fn check_child(child: usize, parent: usize, range: SyntaxRange) -> Result<()> {
    if child < parent {
        Ok(())
    } else {
        Err(Error::new(
            FaultKind::Internal,
            range.span(),
            "a syntax tree is not in postorder",
        ))
    }
}

fn take_node(
    nodes: &mut [Option<SyntaxNode>],
    index: usize,
    range: SyntaxRange,
) -> Result<SyntaxNode> {
    nodes
        .get_mut(index)
        .and_then(Option::take)
        .ok_or_else(|| missing_node(range))
}

fn take_val(
    vals: &mut [Option<BuiltValue>],
    index: usize,
    range: SyntaxRange,
) -> Result<BuiltValue> {
    vals.get_mut(index)
        .and_then(Option::take)
        .ok_or_else(|| missing_operand(range))
}

fn store_val(
    vals: &mut [Option<BuiltValue>],
    index: usize,
    value: BuiltValue,
    range: SyntaxRange,
) -> Result<()> {
    match vals.get_mut(index) {
        Some(slot) => {
            *slot = Some(value);
            Ok(())
        }
        None => Err(Error::new(
            FaultKind::Internal,
            range.span(),
            "a syntax node index is out of range",
        )),
    }
}

fn pop_built(values: &mut Vec<BuiltValue>) -> Result<BuiltValue> {
    values
        .pop()
        .ok_or_else(|| domain::internal("missing value on term builder stack"))
}

fn pop_built_n(values: &mut Vec<BuiltValue>, count: usize) -> Result<Vec<BuiltValue>> {
    if values.len() < count {
        return Err(domain::internal("value stack underflow in term builder"));
    }
    let start = values.len() - count;
    Ok(values.split_off(start))
}

fn missing_node(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Internal,
        range.span(),
        "a syntax node is missing or already visited",
    )
}

fn missing_operand(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Internal,
        range.span(),
        "a syntax node whose operand is not built or already taken",
    )
}

fn spanned<T>(result: Result<T>, range: SyntaxRange) -> Result<T> {
    match result {
        Ok(value) => Ok(value),
        Err(error) => Err(error.with_default_span(range.span())),
    }
}
