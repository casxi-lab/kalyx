//! Iterative, registry-driven scoped refinement for [`FunctionValue`].
//!
//! Operates strictly through the public accessors and constructors of [`Term`],
//! [`Assumptions::query`], and the static slots of `crate::registry`
//! (`registry::lookup`, `registry::record`, `registry::items`, and
//! `registry::identity`). No function names or separate per-function tables are
//! hardcoded here, and no function uses native recursion over term or
//! condition trees: traversal runs over a single explicit heap stack and
//! charges every visited node and rewrite step to the request [`Context`].

use std::cmp::Ordering;

use crate::assumptions::{Assumptions, Property};
use crate::number::{Integer, Rational};
use crate::registry::{
    self, FunctionDomain, FunctionId, FunctionIdentity, FunctionIdentityClass,
    FunctionIdentityCondition, FunctionIdentityId, FunctionItems, FunctionPeriod, FunctionRange,
    FunctionRecord, FunctionSignRule, FunctionZerosAndPoles,
};
use crate::term::{CallClass, CondShape, Relation, Term, TermKind};
use crate::{Context, Evidence, Result, Truth};

use super::FunctionValue;
use super::domain;
use super::witness;

/// Work units charged per refinement traversal or local rewrite step.
const REFINE_CHARGE: u64 = 1;

/// The six scoped and domain-preserving registry identities evaluated by
/// [`FunctionValue::refine`].
const SCOPED_IDENTITIES: [FunctionIdentityId; 6] = [
    FunctionIdentityId::SqrtSq,
    FunctionIdentityId::LogExp,
    FunctionIdentityId::ExpLog,
    FunctionIdentityId::SinAsin,
    FunctionIdentityId::CosAcos,
    FunctionIdentityId::TanAtan,
];

/// Reads `registry::items(id)` while optionally recording test instrumentation.
fn read_items_tracked(id: FunctionId, track: bool) -> FunctionItems {
    #[cfg(test)]
    if track {
        refine_counters::record_registry_items();
    }
    #[cfg(not(test))]
    let _ = track;
    registry::items(id)
}

/// Reads `registry::items(id)` while recording test instrumentation.
fn read_items(id: FunctionId) -> FunctionItems {
    read_items_tracked(id, true)
}

/// Reads `registry::identity(id)` while recording test instrumentation.
fn read_identity(id: FunctionIdentityId) -> FunctionIdentity {
    #[cfg(test)]
    refine_counters::record_registry_identity();
    registry::identity(id)
}

/// Queries `scope.query(term, property, context)` while optionally recording
/// test instrumentation.
fn query_property_tracked(
    scope: &Assumptions,
    term: &Term,
    property: Property,
    track: bool,
    context: &mut Context,
) -> Result<(Truth, Evidence)> {
    #[cfg(test)]
    if track {
        refine_counters::record_assumptions_query();
    }
    #[cfg(not(test))]
    let _ = track;
    scope.query(term, property, context)
}

/// Queries `scope.query(term, property, context)` while recording test
/// instrumentation.
fn query_property(
    scope: &Assumptions,
    term: &Term,
    property: Property,
    context: &mut Context,
) -> Result<(Truth, Evidence)> {
    query_property_tracked(scope, term, property, true, context)
}

/// Extracts the UTF-8 name slice of a registry record.
fn record_name(record: &FunctionRecord) -> Result<&str> {
    let bytes = record
        .name
        .get(..record.length)
        .ok_or_else(|| domain::internal("registered function name exceeds capacity"))?;
    std::str::from_utf8(bytes)
        .map_err(|_| domain::internal("registered function name is not UTF-8"))
}

/// Result of refining one value or condition node.
struct RefinedNode {
    term: Term,
    extra_conds: Vec<Term>,
}

/// One step on the unified explicit heap stack for iterative value and
/// condition refinement.
enum RefineStep {
    Visit(Term),
    FinishPower {
        exponent: i64,
    },
    FinishProduct {
        coeff: Rational,
        count: usize,
    },
    FinishSum {
        constant: Rational,
        coeffs: Vec<Rational>,
    },
    FinishRegisteredCall {
        id: FunctionId,
        arity: usize,
    },
    PiecewiseAfterCond {
        then_branch: Term,
        else_branch: Term,
    },
    PiecewiseSelected,
    PiecewiseBoth,
    FinishComparison {
        relation: Relation,
        carried: Vec<Term>,
    },
    FinishPredicate {
        property: String,
        carried: Vec<Term>,
    },
    FinishNot,
    FinishConnective {
        is_and: bool,
        count: usize,
    },
}

/// Refines `value` under the merged scope `value.assumptions().merge(extra)`.
pub(super) fn refine(
    value: &FunctionValue,
    extra: &Assumptions,
    context: &mut Context,
) -> Result<FunctionValue> {
    let scope = value.assumptions().merge(extra, context)?;
    // A witness can lie in an operand inside a scoped call of the value.
    let whole = value.holds_scoped_call();

    // Iteratively refine the value term and remove any newly exposed
    // cancelled negative-exponent witnesses until witness removal makes no
    // further change.
    //
    // `scope` can select a branch of a call that a witness holds, and what the
    // branch needs would be lost with it, so the witnesses go first.
    let (mut current_term, condition) = if value.separated || !whole {
        (value.term().clone(), value.condition().clone())
    } else {
        let (term, condition) = witness::separate_witnesses(value, context)?;
        let empty = Assumptions::new();
        (term, refine_condition(condition, &empty, whole, context)?)
    };
    let mut all_extra_conds: Vec<Term> = Vec::new();
    loop {
        context.charge(REFINE_CHARGE)?;
        let refined = refine_tree(&current_term, &scope, whole, context)?;
        all_extra_conds.extend(refined.extra_conds);
        let (clean_term, witness_cond) = witness::remove_witnesses(&refined.term, whole, context)?;
        if domain::is_truth(&witness_cond) != Some(true) {
            all_extra_conds.push(witness_cond);
        }
        if clean_term.equals(&refined.term, context)? {
            current_term = clean_term;
            break;
        }
        current_term = clean_term;
    }

    // Conjoin the original domain condition with any newly preserved
    // conditions and simplify under the merged scope.
    let mut cond_parts = Vec::with_capacity(all_extra_conds.len().saturating_add(1));
    cond_parts.push(condition);
    cond_parts.extend(all_extra_conds);
    let joined = domain::conjoin(&cond_parts, context)?;
    let current_cond = refine_condition(joined, &scope, whole, context)?;

    // `FunctionValue::separated` rejects literal `false` with
    // `Fault(OutsideDomain)` and checks combined `LimitScope::Value` storage.
    let mut result = FunctionValue::separated(current_term, current_cond, scope, context)?;
    // A condition that stays in the term adds nothing to a given condition.
    result.separated = value.separated;
    Ok(result)
}

/// Refines `condition` under `scope` until the conditions that its operands
/// leave change nothing further.
fn refine_condition(
    condition: Term,
    scope: &Assumptions,
    whole: bool,
    context: &mut Context,
) -> Result<Term> {
    let mut current_cond = condition;
    loop {
        context.charge(REFINE_CHARGE)?;
        let refined_cond = refine_tree(&current_cond, scope, whole, context)?;
        if refined_cond.extra_conds.is_empty() {
            return Ok(refined_cond.term);
        }
        let mut next_parts = Vec::with_capacity(refined_cond.extra_conds.len().saturating_add(1));
        next_parts.push(refined_cond.term);
        next_parts.extend(refined_cond.extra_conds);
        let next_cond = absorb_and_or(domain::conjoin(&next_parts, context)?, context)?;
        if next_cond.equals(&current_cond, context)? {
            return Ok(next_cond);
        }
        current_cond = next_cond;
    }
}

/// One step on the explicit heap stack of [`simplify_condition_tree_only`].
enum CondOnlyStep {
    Visit(Term),
    FinishNot,
    FinishConnective { is_and: bool, count: usize },
}

/// Simplifies a condition `cond` under `scope` without applying any of
/// `refine`'s value-rewriting rules and without mutating `refine_counters`.
///
/// Atomic comparisons and property predicates are decided directly against
/// `scope` without descending into value operands; whenever an atomic
/// condition folds to a truth literal, the full domain obligations of its
/// erased value operands are preserved and conjoined to fixed point.
pub(super) fn simplify_condition_only(
    cond: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    if !cond.is_condition() {
        return Err(domain::internal(
            "simplify_condition_only requires a condition",
        ));
    }
    let mut current_cond = cond.clone();
    loop {
        context.charge(REFINE_CHARGE)?;
        let simplified =
            simplify_condition_tree_only(&current_cond, scope, OnDecided::Collect, context)?;
        if simplified.extra_conds.is_empty() {
            current_cond = simplified.term;
            break;
        }
        let mut next_parts = Vec::with_capacity(simplified.extra_conds.len().saturating_add(1));
        next_parts.push(simplified.term);
        next_parts.extend(simplified.extra_conds);
        let next_cond = absorb_and_or(domain::conjoin(&next_parts, context)?, context)?;
        if next_cond.equals(&current_cond, context)? {
            current_cond = next_cond;
            break;
        }
        current_cond = next_cond;
    }
    Ok(current_cond)
}

/// Simplifies `cond` as [`simplify_condition_only`] does, but keeps every atomic
/// condition that has no truth value at some point that `scope` allows. The
/// result is true, false and without a truth value at the same points as `cond`,
/// not only true at the same ones.
pub(super) fn simplify_condition_exactly(
    cond: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    context.charge(REFINE_CHARGE)?;
    Ok(simplify_condition_tree_only(cond, scope, OnDecided::Keep, context)?.term)
}

/// The one truth value that `cond` can have at the points that `scope` allows, if
/// this decides it. It says nothing on the points where `cond` has none.
pub(super) fn condition_truth(
    cond: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Option<bool>> {
    context.charge(REFINE_CHARGE)?;
    let written = simplify_condition_tree_only(cond, scope, OnDecided::Forget, context)?.term;
    Ok(domain::is_truth(&written))
}

/// What becomes of the domain of the operands of a decided atomic condition, which
/// the truth literal does not show.
#[derive(Clone, Copy)]
enum OnDecided {
    /// It is collected as a further condition.
    Collect,
    /// The condition is kept unless `scope` implies the domain.
    Keep,
    /// It is lost.
    Forget,
}

/// The atomic condition `node`, decided as `decided`, whose operands are `erased`.
fn decided_atom(
    node: Term,
    decided: bool,
    erased: &[Term],
    scope: &Assumptions,
    on_decided: OnDecided,
    context: &mut Context,
) -> Result<RefinedNode> {
    let mut extra_conds = Vec::new();
    match on_decided {
        OnDecided::Collect => extra_conds = erased_term_domain(erased, context)?,
        OnDecided::Keep if !defined_everywhere(erased, scope, context)? => {
            return Ok(RefinedNode {
                term: node,
                extra_conds,
            });
        }
        OnDecided::Keep | OnDecided::Forget => {}
    }
    let term = Term::truth(decided, context)?;
    Ok(RefinedNode { term, extra_conds })
}

/// Whether `scope` shows that every one of `terms` has a value at every point that
/// it allows. A `piecewise`, `substitute` or `derivative` counts as one that may
/// have none: the domain of nested ones can be exponentially longer than they are.
fn defined_everywhere(terms: &[Term], scope: &Assumptions, context: &mut Context) -> Result<bool> {
    for term in terms {
        if super::series::contains_formal(term, context)? {
            return Ok(false);
        }
    }
    let conds = erased_term_domain(terms, context)?;
    let domain = domain::conjoin(&conds, context)?;
    let implied = simplify_condition_tree_only(&domain, scope, OnDecided::Forget, context)?;
    Ok(domain::is_truth(&implied.term) == Some(true))
}

/// Runs one iterative explicit-stack condition-only simplification pass over
/// condition tree `root`.
fn simplify_condition_tree_only(
    root: &Term,
    scope: &Assumptions,
    on_decided: OnDecided,
    context: &mut Context,
) -> Result<RefinedNode> {
    let mut steps = vec![CondOnlyStep::Visit(root.clone())];
    let mut results: Vec<RefinedNode> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            CondOnlyStep::Visit(node) => {
                context.charge(REFINE_CHARGE)?;
                let Some((shape, children)) = node.as_condition() else {
                    return Err(domain::internal(
                        "non-condition term reached simplify_condition_only",
                    ));
                };
                match shape {
                    CondShape::Truth(_) | CondShape::Defined => {
                        results.push(RefinedNode {
                            term: node,
                            extra_conds: Vec::new(),
                        });
                    }
                    CondShape::Comparison(relation) => {
                        if children.len() != 2 {
                            return Err(domain::internal(
                                "comparison condition does not have 2 operands",
                            ));
                        }
                        let lhs = &children[0];
                        let rhs = &children[1];
                        if let Some(decided) =
                            decide_comparison_tracked(scope, *relation, lhs, rhs, false, context)?
                        {
                            let operands = [lhs.clone(), rhs.clone()];
                            results.push(decided_atom(
                                node, decided, &operands, scope, on_decided, context,
                            )?);
                        } else {
                            results.push(RefinedNode {
                                term: node,
                                extra_conds: Vec::new(),
                            });
                        }
                    }
                    CondShape::Predicate(property) => {
                        if children.len() != 1 {
                            return Err(domain::internal(
                                "predicate condition does not have 1 operand",
                            ));
                        }
                        let operand = &children[0];
                        let prop = property.parse::<Property>().map_err(|_| {
                            domain::internal("predicate condition has unknown property")
                        })?;
                        let (truth, _) =
                            query_property_tracked(scope, operand, prop, false, context)?;
                        if let Some(decided) = truth_to_bool(truth) {
                            let operands = [operand.clone()];
                            results.push(decided_atom(
                                node, decided, &operands, scope, on_decided, context,
                            )?);
                        } else {
                            results.push(RefinedNode {
                                term: node,
                                extra_conds: Vec::new(),
                            });
                        }
                    }
                    CondShape::Not => {
                        if children.len() != 1 {
                            return Err(domain::internal("not condition does not have 1 operand"));
                        }
                        steps.push(CondOnlyStep::FinishNot);
                        steps.push(CondOnlyStep::Visit(children[0].clone()));
                    }
                    CondShape::And => {
                        steps.push(CondOnlyStep::FinishConnective {
                            is_and: true,
                            count: children.len(),
                        });
                        for child in children.iter().rev() {
                            steps.push(CondOnlyStep::Visit(child.clone()));
                        }
                    }
                    CondShape::Or => {
                        steps.push(CondOnlyStep::FinishConnective {
                            is_and: false,
                            count: children.len(),
                        });
                        for child in children.iter().rev() {
                            steps.push(CondOnlyStep::Visit(child.clone()));
                        }
                    }
                }
            }
            CondOnlyStep::FinishNot => {
                let operand = pop_one(&mut results)?;
                let term = Term::not(&operand.term, context)?;
                results.push(RefinedNode {
                    term,
                    extra_conds: operand.extra_conds,
                });
            }
            CondOnlyStep::FinishConnective { is_and, count } => {
                let items = pop_n(&mut results, count)?;
                let finished = finish_connective_tracked(is_and, items, scope, false, context)?;
                results.push(finished);
            }
        }
    }

    if results.len() != 1 {
        return Err(domain::internal(
            "condition-only simplification stack did not produce a single root result",
        ));
    }
    results
        .pop()
        .ok_or_else(|| domain::internal("missing root result on condition-only stack"))
}

/// Runs the unified iterative explicit-stack refinement pass over a value or
/// condition tree `root`.
///
/// `whole` is whether the refined value holds a scoped call, for the witnesses
/// that are removed from the operands of conditions.
fn refine_tree(
    root: &Term,
    scope: &Assumptions,
    whole: bool,
    context: &mut Context,
) -> Result<RefinedNode> {
    let mut steps = vec![RefineStep::Visit(root.clone())];
    let mut results: Vec<RefinedNode> = Vec::new();

    while let Some(step) = steps.pop() {
        run_step(step, scope, whole, &mut steps, &mut results, context)?;
    }

    if results.len() != 1 {
        return Err(domain::internal(
            "refinement stack did not produce a single root result",
        ));
    }
    results
        .pop()
        .ok_or_else(|| domain::internal("missing root result on refinement stack"))
}

/// Executes one step of the explicit heap stack.
fn run_step(
    step: RefineStep,
    scope: &Assumptions,
    whole: bool,
    steps: &mut Vec<RefineStep>,
    results: &mut Vec<RefinedNode>,
    context: &mut Context,
) -> Result<()> {
    match step {
        RefineStep::Visit(node) => {
            context.charge(REFINE_CHARGE)?;
            visit_node(node, steps, results)
        }
        RefineStep::FinishPower { exponent } => {
            let base = pop_one(results)?;
            let term = base.term.power(exponent, context)?;
            results.push(RefinedNode {
                term,
                extra_conds: base.extra_conds,
            });
            Ok(())
        }
        RefineStep::FinishProduct { coeff, count } => {
            let items = pop_n(results, count)?;
            let mut factors = Vec::with_capacity(count.saturating_add(1));
            let mut extra_conds = Vec::new();
            if coeff != Rational::from(1_i64) {
                factors.push(Term::number(coeff, context)?);
            }
            for item in items {
                factors.push(item.term);
                extra_conds.extend(item.extra_conds);
            }
            let term = Term::product(&factors, context)?;
            results.push(RefinedNode { term, extra_conds });
            Ok(())
        }
        RefineStep::FinishSum { constant, coeffs } => {
            let items = pop_n(results, coeffs.len())?;
            let mut summands = Vec::with_capacity(coeffs.len().saturating_add(1));
            let mut extra_conds = Vec::new();
            if !constant.is_zero() {
                summands.push(Term::number(constant, context)?);
            }
            for (coeff, item) in coeffs.iter().zip(items) {
                context.charge(REFINE_CHARGE)?;
                extra_conds.extend(item.extra_conds);
                if coeff.is_zero() {
                    let zero = Term::number(Rational::from(0_i64), context)?;
                    summands.push(Term::product(&[zero, item.term], context)?);
                } else if *coeff == Rational::from(1_i64) {
                    summands.push(item.term);
                } else {
                    let num = Term::number(coeff.clone(), context)?;
                    summands.push(Term::product(&[num, item.term], context)?);
                }
            }
            let term = Term::sum(&summands, context)?;
            results.push(RefinedNode { term, extra_conds });
            Ok(())
        }
        RefineStep::FinishRegisteredCall { id, arity } => {
            let items = pop_n(results, arity)?;
            let mut args = Vec::with_capacity(arity);
            let mut extra_conds = Vec::new();
            for item in items {
                args.push(item.term);
                extra_conds.extend(item.extra_conds);
            }
            let record = registry::record(id);
            let name = record_name(&record)?;
            let rebuilt = Term::call(name, &args, context)?;
            let refined = local_refine_call(rebuilt, scope, &mut extra_conds, context)?;
            results.push(RefinedNode {
                term: refined,
                extra_conds,
            });
            Ok(())
        }
        RefineStep::PiecewiseAfterCond {
            then_branch,
            else_branch,
        } => {
            let Some(cond_val) = results.last() else {
                return Err(domain::internal(
                    "missing piecewise condition on refinement stack",
                ));
            };
            match domain::is_truth(&cond_val.term) {
                Some(true) => {
                    steps.push(RefineStep::PiecewiseSelected);
                    steps.push(RefineStep::Visit(then_branch));
                }
                Some(false) => {
                    steps.push(RefineStep::PiecewiseSelected);
                    steps.push(RefineStep::Visit(else_branch));
                }
                None => {
                    steps.push(RefineStep::PiecewiseBoth);
                    steps.push(RefineStep::Visit(else_branch));
                    steps.push(RefineStep::Visit(then_branch));
                }
            }
            Ok(())
        }
        RefineStep::PiecewiseSelected => {
            let sel = pop_one(results)?;
            let mut cond_val = pop_one(results)?;
            cond_val.extra_conds.extend(sel.extra_conds);
            results.push(RefinedNode {
                term: sel.term,
                extra_conds: cond_val.extra_conds,
            });
            Ok(())
        }
        RefineStep::PiecewiseBoth => {
            let else_val = pop_one(results)?;
            let then_val = pop_one(results)?;
            let cond_val = pop_one(results)?;
            let finished = finish_piecewise_both(cond_val, then_val, else_val, context)?;
            results.push(finished);
            Ok(())
        }
        RefineStep::FinishComparison { relation, carried } => {
            let right = pop_one(results)?;
            let left = pop_one(results)?;
            let (clean_left, w_left) = witness::remove_witnesses(&left.term, whole, context)?;
            let (clean_right, w_right) = witness::remove_witnesses(&right.term, whole, context)?;
            let left_changed = !clean_left.equals(&left.term, context)?;
            let right_changed = !clean_right.equals(&right.term, context)?;
            if left_changed || right_changed {
                let mut next_carried = carried;
                next_carried.extend(left.extra_conds);
                next_carried.extend(right.extra_conds);
                if domain::is_truth(&w_left) != Some(true) {
                    next_carried.push(w_left);
                }
                if domain::is_truth(&w_right) != Some(true) {
                    next_carried.push(w_right);
                }
                steps.push(RefineStep::FinishComparison {
                    relation,
                    carried: next_carried,
                });
                steps.push(RefineStep::Visit(clean_right));
                steps.push(RefineStep::Visit(clean_left));
                return Ok(());
            }
            let finished = finish_comparison(relation, left, right, carried, scope, context)?;
            results.push(finished);
            Ok(())
        }
        RefineStep::FinishPredicate { property, carried } => {
            let operand = pop_one(results)?;
            let (clean_op, w_op) = witness::remove_witnesses(&operand.term, whole, context)?;
            if !clean_op.equals(&operand.term, context)? {
                let mut next_carried = carried;
                next_carried.extend(operand.extra_conds);
                if domain::is_truth(&w_op) != Some(true) {
                    next_carried.push(w_op);
                }
                steps.push(RefineStep::FinishPredicate {
                    property,
                    carried: next_carried,
                });
                steps.push(RefineStep::Visit(clean_op));
                return Ok(());
            }
            let finished = finish_predicate(&property, operand, carried, scope, context)?;
            results.push(finished);
            Ok(())
        }
        RefineStep::FinishNot => {
            let operand = pop_one(results)?;
            let term = Term::not(&operand.term, context)?;
            results.push(RefinedNode {
                term,
                extra_conds: operand.extra_conds,
            });
            Ok(())
        }
        RefineStep::FinishConnective { is_and, count } => {
            let items = pop_n(results, count)?;
            let finished = finish_connective(is_and, items, scope, context)?;
            results.push(finished);
            Ok(())
        }
    }
}

/// Dispatches one visited value or condition node onto `steps` or `results`.
fn visit_node(
    node: Term,
    steps: &mut Vec<RefineStep>,
    results: &mut Vec<RefinedNode>,
) -> Result<()> {
    match node.kind() {
        TermKind::Number | TermKind::Constant | TermKind::Symbol => {
            results.push(RefinedNode {
                term: node,
                extra_conds: Vec::new(),
            });
            Ok(())
        }
        TermKind::Power => {
            let Some((base, exponent)) = node.as_power() else {
                return Err(domain::internal("power term without base and exponent"));
            };
            steps.push(RefineStep::FinishPower { exponent });
            steps.push(RefineStep::Visit(base.clone()));
            Ok(())
        }
        TermKind::Product => {
            let Some((coeff, factors)) = node.as_product() else {
                return Err(domain::internal(
                    "product term without coefficient and factors",
                ));
            };
            steps.push(RefineStep::FinishProduct {
                coeff: coeff.clone(),
                count: factors.len(),
            });
            for factor in factors.iter().rev() {
                steps.push(RefineStep::Visit(factor.clone()));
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
            steps.push(RefineStep::FinishSum {
                constant: constant.clone(),
                coeffs: coeffs.to_vec(),
            });
            for core in cores.iter().rev() {
                steps.push(RefineStep::Visit(core.clone()));
            }
            Ok(())
        }
        TermKind::Call => visit_call(node, steps, results),
        TermKind::Condition => visit_condition(node, steps, results),
    }
}

/// Dispatches a `Call` node (`Registered` or `Formal`).
///
/// Formal `derivative` and `substitute` calls remain opaque atoms.
fn visit_call(
    node: Term,
    steps: &mut Vec<RefineStep>,
    results: &mut Vec<RefinedNode>,
) -> Result<()> {
    match node.call_class() {
        Some(CallClass::Registered) => {
            let Some(head) = node.as_call() else {
                return Err(domain::internal("registered call term without head name"));
            };
            let Some(id) = registry::lookup(head.as_bytes()) else {
                return Err(domain::internal("registered call head not in registry"));
            };
            let args = node.children();
            steps.push(RefineStep::FinishRegisteredCall {
                id,
                arity: args.len(),
            });
            for arg in args.iter().rev() {
                steps.push(RefineStep::Visit(arg.clone()));
            }
            Ok(())
        }
        Some(CallClass::Formal) => {
            if node.as_call() == Some("piecewise") && node.children().len() == 3 {
                let children = node.children();
                steps.push(RefineStep::PiecewiseAfterCond {
                    then_branch: children[1].clone(),
                    else_branch: children[2].clone(),
                });
                steps.push(RefineStep::Visit(children[0].clone()));
            } else {
                // Opaque formal calls (`derivative`, `substitute`) remain untouched.
                results.push(RefinedNode {
                    term: node,
                    extra_conds: Vec::new(),
                });
            }
            Ok(())
        }
        _ => Err(domain::internal("call term without call class")),
    }
}

/// Dispatches a `Condition` node; `Truth` and `Defined` remain leaf/opaque nodes.
fn visit_condition(
    node: Term,
    steps: &mut Vec<RefineStep>,
    results: &mut Vec<RefinedNode>,
) -> Result<()> {
    let Some((shape, children)) = node.as_condition() else {
        return Err(domain::internal("condition term without shape"));
    };
    match shape {
        CondShape::Truth(_) | CondShape::Defined => {
            results.push(RefinedNode {
                term: node,
                extra_conds: Vec::new(),
            });
            Ok(())
        }
        CondShape::Comparison(relation) => {
            if children.len() != 2 {
                return Err(domain::internal(
                    "comparison condition does not have 2 operands",
                ));
            }
            steps.push(RefineStep::FinishComparison {
                relation: *relation,
                carried: Vec::new(),
            });
            steps.push(RefineStep::Visit(children[1].clone()));
            steps.push(RefineStep::Visit(children[0].clone()));
            Ok(())
        }
        CondShape::Predicate(property) => {
            if children.len() != 1 {
                return Err(domain::internal(
                    "predicate condition does not have 1 operand",
                ));
            }
            steps.push(RefineStep::FinishPredicate {
                property: property.clone(),
                carried: Vec::new(),
            });
            steps.push(RefineStep::Visit(children[0].clone()));
            Ok(())
        }
        CondShape::Not => {
            if children.len() != 1 {
                return Err(domain::internal("not condition does not have 1 operand"));
            }
            steps.push(RefineStep::FinishNot);
            steps.push(RefineStep::Visit(children[0].clone()));
            Ok(())
        }
        CondShape::And => {
            steps.push(RefineStep::FinishConnective {
                is_and: true,
                count: children.len(),
            });
            for child in children.iter().rev() {
                steps.push(RefineStep::Visit(child.clone()));
            }
            Ok(())
        }
        CondShape::Or => {
            steps.push(RefineStep::FinishConnective {
                is_and: false,
                count: children.len(),
            });
            for child in children.iter().rev() {
                steps.push(RefineStep::Visit(child.clone()));
            }
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// Local registered-call normalization rules

/// Repeatedly applies local registry-driven refinement rules to `term` while
/// it remains a registered call (or a negated registered call produced by odd
/// parity after a periodic shift, such as `sin(2*pi - asin(x)) -> -sin(asin(x)) -> -x`).
fn local_refine_call(
    mut term: Term,
    scope: &Assumptions,
    extra_conds: &mut Vec<Term>,
    context: &mut Context,
) -> Result<Term> {
    let mut negated = false;
    loop {
        if let Some((coeff, factors)) = term.as_product()
            && *coeff == Rational::from(-1_i64)
            && factors.len() == 1
            && factors[0].kind() == TermKind::Call
            && factors[0].call_class() == Some(CallClass::Registered)
        {
            negated = !negated;
            term = factors[0].clone();
            continue;
        }
        if term.kind() != TermKind::Call || term.call_class() != Some(CallClass::Registered) {
            break;
        }
        context.charge(REFINE_CHARGE)?;
        let Some(head) = term.as_call() else {
            return Err(domain::internal("registered call term without head name"));
        };
        let Some(id) = registry::lookup(head.as_bytes()) else {
            return Err(domain::internal("registered call head not in registry"));
        };
        let args = term.children();
        let items = read_items(id);

        if let Some(next) = try_period_rule(id, &items, args, context)? {
            term = next;
            continue;
        }
        if let Some(next) = try_sign_rule(&items, args, scope, context)? {
            term = next;
            continue;
        }
        if let Some(next) = try_identity_rules(id, args, scope, extra_conds, context)? {
            term = next;
            continue;
        }
        break;
    }
    if negated {
        term.negate(context)
    } else {
        Ok(term)
    }
}

/// Applies canonical half-open periodic shifts from `items.period`.
fn try_period_rule(
    id: FunctionId,
    items: &FunctionItems,
    args: &[Term],
    context: &mut Context,
) -> Result<Option<Term>> {
    match items.period {
        FunctionPeriod::Empty | FunctionPeriod::NoPeriod => Ok(None),
        FunctionPeriod::TwoPi => {
            let Some(u) = args.first() else {
                return Err(domain::internal("periodic call without operand"));
            };
            let Some(q) = extract_pi_coeff(u, context)? else {
                return Ok(None);
            };
            let Some(k) = period_shift(&q, 2, context)? else {
                return Ok(None);
            };
            let shift = k.multiply(&Integer::from(2_i64), context)?;
            let shifted = subtract_pi_multiple(u, shift, context)?;
            let record = registry::record(id);
            let name = record_name(&record)?;
            Ok(Some(Term::call(name, &[shifted], context)?))
        }
        FunctionPeriod::Pi => {
            let Some(u) = args.first() else {
                return Err(domain::internal("periodic call without operand"));
            };
            let Some(q) = extract_pi_coeff(u, context)? else {
                return Ok(None);
            };
            let Some(k) = period_shift(&q, 1, context)? else {
                return Ok(None);
            };
            let shifted = subtract_pi_multiple(u, k, context)?;
            let record = registry::record(id);
            let name = record_name(&record)?;
            Ok(Some(Term::call(name, &[shifted], context)?))
        }
        FunctionPeriod::TwoPiI => {
            let Some(u) = args.first() else {
                return Err(domain::internal("periodic call without operand"));
            };
            let Some(q) = extract_ipi_coeff(u, context)? else {
                return Ok(None);
            };
            let Some(k) = period_shift(&q, 2, context)? else {
                return Ok(None);
            };
            let shift = k.multiply(&Integer::from(2_i64), context)?;
            let shifted = subtract_ipi_multiple(u, shift, context)?;
            let record = registry::record(id);
            let name = record_name(&record)?;
            Ok(Some(Term::call(name, &[shifted], context)?))
        }
    }
}

/// Applies proved sign rules from `items.sign_rule`.
fn try_sign_rule(
    items: &FunctionItems,
    args: &[Term],
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Option<Term>> {
    match items.sign_rule {
        FunctionSignRule::Empty | FunctionSignRule::NoSignRule => Ok(None),
        FunctionSignRule::Modulus => {
            let Some(u) = args.first() else {
                return Err(domain::internal("modulus call without operand"));
            };
            if query_property(scope, u, Property::Nonnegative, context)?
                == (Truth::True, Evidence::Proved)
            {
                return Ok(Some(u.clone()));
            }
            if query_property(scope, u, Property::Nonpositive, context)?
                == (Truth::True, Evidence::Proved)
            {
                return Ok(Some(u.negate(context)?));
            }
            Ok(None)
        }
    }
}

/// Evaluates the scoped (`UnderAssumption`) and domain-preserving
/// (`KeepsLeftDomain`) registry identity entries matching `id`.
fn try_identity_rules(
    id: FunctionId,
    args: &[Term],
    scope: &Assumptions,
    extra_conds: &mut Vec<Term>,
    context: &mut Context,
) -> Result<Option<Term>> {
    if args.len() != 1 {
        return Ok(None);
    }
    let operand = &args[0];

    for ident_id in SCOPED_IDENTITIES {
        let entry = read_identity(ident_id);
        if entry.count < 2 || entry.records[0] != id {
            continue;
        }
        match entry.class {
            FunctionIdentityClass::Unconditional => {}
            FunctionIdentityClass::UnderAssumption => match (entry.id, entry.condition) {
                (FunctionIdentityId::SqrtSq, FunctionIdentityCondition::Real) => {
                    if let Some((u, 2)) = operand.as_power()
                        && query_property(scope, u, Property::Real, context)?
                            == (Truth::True, Evidence::Proved)
                    {
                        let target_record = registry::record(entry.records[1]);
                        let target_name = record_name(&target_record)?;
                        return Ok(Some(Term::call(
                            target_name,
                            std::slice::from_ref(u),
                            context,
                        )?));
                    }
                }
                (FunctionIdentityId::LogExp, FunctionIdentityCondition::PrincipalStrip) => {
                    if let Some(u) = match_unary_call(operand, entry.records[1])
                        && in_principal_strip(u, scope, context)?
                    {
                        return Ok(Some(u.clone()));
                    }
                }
                _ => {}
            },
            FunctionIdentityClass::KeepsLeftDomain => {
                if matches!(
                    entry.condition,
                    FunctionIdentityCondition::Nonzero
                        | FunctionIdentityCondition::RealUnitInterval
                        | FunctionIdentityCondition::Real
                ) && let Some(u) = match_unary_call(operand, entry.records[1])
                {
                    let inner_id = entry.records[1];
                    let inner_record = registry::record(inner_id);
                    let left_domain = domain::call_domain(
                        inner_id,
                        &inner_record,
                        std::slice::from_ref(u),
                        context,
                    )?;
                    extra_conds.push(left_domain);
                    return Ok(Some(u.clone()));
                }
            }
        }
    }
    Ok(None)
}

/// If `term` is a registered unary call resolving to `expected_id`, returns its
/// single operand.
fn match_unary_call(term: &Term, expected_id: FunctionId) -> Option<&Term> {
    if term.kind() != TermKind::Call || term.call_class() != Some(CallClass::Registered) {
        return None;
    }
    let head = term.as_call()?;
    let found_id = registry::lookup(head.as_bytes())?;
    if found_id != expected_id || term.children().len() != 1 {
        return None;
    }
    term.children().first()
}

/// Returns `true` when `u` is proved to lie in the upper-closed principal
/// strip $-\pi < \operatorname{Im} u \le \pi$: either proved `Real`, or an
/// exact additive decomposition $u = r + c \cdot i\pi$ with proved `Real` $r$
/// and rational $-1 < c \le 1$.
fn in_principal_strip(u: &Term, scope: &Assumptions, context: &mut Context) -> Result<bool> {
    if query_property(scope, u, Property::Real, context)? == (Truth::True, Evidence::Proved) {
        return Ok(true);
    }
    let Some(c) = extract_ipi_coeff(u, context)? else {
        return Ok(false);
    };
    let minus_one = Rational::from(-1_i64);
    let one = Rational::from(1_i64);
    if c.compare(&minus_one, context)? != Ordering::Greater
        || c.compare(&one, context)? == Ordering::Greater
    {
        return Ok(false);
    }
    let rest = subtract_rational_ipi(u, &c, context)?;
    Ok(query_property(scope, &rest, Property::Real, context)? == (Truth::True, Evidence::Proved))
}

// ---------------------------------------------------------------------------
// Exact additive pi / i*pi decomposition and canonical period shift

/// Extracts the nonzero rational coefficient $q$ of the additive $\pi$ term in
/// canonical `term`, if present.
fn extract_pi_coeff(term: &Term, context: &mut Context) -> Result<Option<Rational>> {
    if term.as_constant() == Some("pi") {
        return Ok(Some(Rational::from(1_i64)));
    }
    if let Some((coeff, factors)) = term.as_product() {
        if !coeff.is_zero() && factors.len() == 1 && factors[0].as_constant() == Some("pi") {
            return Ok(Some(coeff.clone()));
        }
        return Ok(None);
    }
    if let Some((_, coeffs, cores)) = term.as_sum() {
        for (coeff, core) in coeffs.iter().zip(cores.iter()) {
            context.charge(REFINE_CHARGE)?;
            if !coeff.is_zero() && core.as_constant() == Some("pi") {
                return Ok(Some(coeff.clone()));
            }
        }
    }
    Ok(None)
}

/// Whether `factors` is the canonical two-constant factor list `[i, pi]`.
fn is_ipi_factors(factors: &[Term]) -> bool {
    factors.len() == 2
        && factors[0].as_constant() == Some("i")
        && factors[1].as_constant() == Some("pi")
}

/// Extracts the nonzero rational coefficient $q$ of the additive $i\pi$ term
/// in canonical `term`, if present.
fn extract_ipi_coeff(term: &Term, context: &mut Context) -> Result<Option<Rational>> {
    if let Some((coeff, factors)) = term.as_product() {
        if !coeff.is_zero() && is_ipi_factors(factors) {
            return Ok(Some(coeff.clone()));
        }
        return Ok(None);
    }
    if let Some((_, coeffs, cores)) = term.as_sum() {
        for (coeff, core) in coeffs.iter().zip(cores.iter()) {
            context.charge(REFINE_CHARGE)?;
            if !coeff.is_zero()
                && let Some((_, factors)) = core.as_product()
                && is_ipi_factors(factors)
            {
                return Ok(Some(coeff.clone()));
            }
        }
    }
    Ok(None)
}

/// Computes the exact nonzero integer shift $k$ mapping rational $q = a / b$
/// ($b > 0$) into the half-open canonical interval $(-P/2, P/2]$ via
/// $k = \lfloor (2 a + D - 1) / (2 D) \rfloor$ where $D = b \cdot P$.
///
/// Returns `Ok(None)` when $q$ already lies in $(-P/2, P/2]$.
fn period_shift(q: &Rational, period: i64, context: &mut Context) -> Result<Option<Integer>> {
    let half_p = Rational::new(Integer::from(period), Integer::from(2_i64), context)?;
    let neg_half_p = half_p.negate(context)?;
    if q.compare(&neg_half_p, context)? == Ordering::Greater
        && q.compare(&half_p, context)? != Ordering::Greater
    {
        return Ok(None);
    }
    let two = Integer::from(2_i64);
    let one = Integer::from(1_i64);
    let p_int = Integer::from(period);
    let two_a = q.numerator().multiply(&two, context)?;
    let d = q.denominator().multiply(&p_int, context)?;
    let two_d = d.multiply(&two, context)?;
    let num_plus_d = two_a.add(&d, context)?;
    let numerator = num_plus_d.subtract(&one, context)?;
    let division = numerator.divide_with_remainder(&two_d, context)?;
    let k = division.quotient().clone();
    if k.is_zero() { Ok(None) } else { Ok(Some(k)) }
}

/// Computes `u - shift * pi`.
fn subtract_pi_multiple(u: &Term, shift: Integer, context: &mut Context) -> Result<Term> {
    let neg_shift = shift.negate(context)?;
    let coeff = Term::number(Rational::from(neg_shift), context)?;
    let pi = Term::constant("pi", context)?;
    let delta = Term::product(&[coeff, pi], context)?;
    Term::sum(&[u.clone(), delta], context)
}

/// Computes `u - shift * (i * pi)` for an integer `shift`.
fn subtract_ipi_multiple(u: &Term, shift: Integer, context: &mut Context) -> Result<Term> {
    subtract_rational_ipi(u, &Rational::from(shift), context)
}

/// Computes `u - coeff * (i * pi)` for a rational `coeff`.
fn subtract_rational_ipi(u: &Term, coeff: &Rational, context: &mut Context) -> Result<Term> {
    let neg_coeff = Term::number(coeff.negate(context)?, context)?;
    let i_const = Term::constant("i", context)?;
    let pi_const = Term::constant("pi", context)?;
    let delta = Term::product(&[neg_coeff, i_const, pi_const], context)?;
    Term::sum(&[u.clone(), delta], context)
}

// ---------------------------------------------------------------------------
// Piecewise and condition simplification helpers

/// Finishes `piecewise(cond, then_val, else_val)` when `cond` remained
/// undecided after refinement.
fn finish_piecewise_both(
    cond_val: RefinedNode,
    then_val: RefinedNode,
    else_val: RefinedNode,
    context: &mut Context,
) -> Result<RefinedNode> {
    if then_val.term.equals(&else_val.term, context)? {
        let cond_c = domain::conjoin(&cond_val.extra_conds, context)?;
        let then_c = domain::conjoin(&then_val.extra_conds, context)?;
        let else_c = domain::conjoin(&else_val.extra_conds, context)?;
        let branch_cond = domain::combine_piecewise_condition(
            &cond_c,
            &cond_val.term,
            &then_c,
            &else_c,
            context,
        )?;
        let mut extra_conds = domain::strict_neg_base_conds(&cond_val.term, context)?;
        extra_conds.push(branch_cond);
        Ok(RefinedNode {
            term: then_val.term,
            extra_conds,
        })
    } else {
        let term = Term::piecewise(&cond_val.term, &then_val.term, &else_val.term, context)?;
        let extra_conds = if cond_val.extra_conds.is_empty()
            && then_val.extra_conds.is_empty()
            && else_val.extra_conds.is_empty()
        {
            Vec::new()
        } else {
            let cond_c = domain::conjoin(&cond_val.extra_conds, context)?;
            let then_c = domain::conjoin(&then_val.extra_conds, context)?;
            let else_c = domain::conjoin(&else_val.extra_conds, context)?;
            let branch_cond = domain::combine_piecewise_condition(
                &cond_c,
                &cond_val.term,
                &then_c,
                &else_c,
                context,
            )?;
            vec![branch_cond]
        };
        Ok(RefinedNode { term, extra_conds })
    }
}

/// Simplifies an atomic comparison `left relation right` under `scope`.
fn finish_comparison(
    relation: Relation,
    left: RefinedNode,
    right: RefinedNode,
    mut extra_conds: Vec<Term>,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<RefinedNode> {
    extra_conds.extend(left.extra_conds);
    extra_conds.extend(right.extra_conds);

    if let Some(decided) = decide_comparison(scope, relation, &left.term, &right.term, context)? {
        let preserved = erased_term_domain(&[left.term, right.term], context)?;
        extra_conds.extend(preserved);
        let term = Term::truth(decided, context)?;
        return Ok(RefinedNode { term, extra_conds });
    }

    let term = Term::comparison(relation, &left.term, &right.term, context)?;
    Ok(RefinedNode { term, extra_conds })
}

/// Simplifies an atomic property predicate `is_<property>(operand)` under `scope`.
fn finish_predicate(
    property: &str,
    operand: RefinedNode,
    mut extra_conds: Vec<Term>,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<RefinedNode> {
    extra_conds.extend(operand.extra_conds);
    let prop = property
        .parse::<Property>()
        .map_err(|_| domain::internal("predicate condition has unknown property"))?;
    let (truth, _) = query_property(scope, &operand.term, prop, context)?;
    if let Some(decided) = truth_to_bool(truth) {
        let preserved = erased_term_domain(std::slice::from_ref(&operand.term), context)?;
        extra_conds.extend(preserved);
        let term = Term::truth(decided, context)?;
        return Ok(RefinedNode { term, extra_conds });
    }
    let term = Term::property(property, &operand.term, context)?;
    Ok(RefinedNode { term, extra_conds })
}

/// One step on the explicit heap stack of [`erased_term_domain`].
enum DomainStep {
    Visit(Term),
    FinishCombine { extra: Option<Term>, count: usize },
    FinishPiecewise(Term),
    FinishConnective { is_and: bool, children: Vec<Term> },
}

/// Iteratively collects the full domain obligations of value or condition
/// operands that are about to be erased when an atomic condition folds to a
/// truth literal.
///
/// Preserves negative-exponent nonzero bases, registered call domains,
/// strong-Kleene connective and `piecewise` branch domains, and opaque
/// `defined(...)` predicates (plus `substitute` binding RHS value domains)
/// without native recursion.
pub(super) fn erased_term_domain(roots: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    let mut out = Vec::new();
    for root in roots {
        let cond = domain_conditions(root, false, context)?;
        if domain::is_truth(&cond) != Some(true) {
            out.push(cond);
        }
    }
    Ok(out)
}

/// `condition`, the condition of a value whose term is `term`, joined with
/// `b != 0` for the base `b` of every negative power that `term` writes, by branch
/// where the power stands in a `piecewise`.
///
/// A power in a `substitute`, a `derivative` or a `defined`, or in an `and` or an
/// `or` of a condition, adds nothing: `condition` has the domain of such a call
/// already, and it is not true where a condition in `term` has no truth value.
pub(super) fn with_written_poles(
    condition: &Term,
    term: &Term,
    context: &mut Context,
) -> Result<Term> {
    if !term.has_negative_power() {
        return Ok(condition.clone());
    }
    let poles = domain_conditions(term, true, context)?;
    if domain::is_truth(&poles) == Some(true) {
        return Ok(condition.clone());
    }
    domain::conjoin(&[condition.clone(), poles], context)
}

/// `condition`, which is simplified, joined with the written poles of `terms`, as
/// [`with_written_poles`] writes them, those of each term simplified under `scope`
/// by themselves. With the poles in it, the simplification of `condition` can take
/// ten times the work and leave it longer.
pub(super) fn with_simplified_poles<'a>(
    condition: Term,
    terms: impl Iterator<Item = &'a Term>,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    let mut conditions = vec![condition];
    for term in terms.filter(|term| term.has_negative_power()) {
        let poles = domain_conditions(term, true, context)?;
        conditions.push(simplify_condition_only(&poles, scope, context)?);
    }
    if conditions.len() == 1 {
        return Ok(conditions.remove(0));
    }
    absorb_and_or(domain::conjoin(&conditions, context)?, context)
}

/// Computes the combined domain condition of one value or condition `root` using
/// an explicit heap stack: the whole domain of an erased operand, or, with
/// `written_poles`, what [`with_written_poles`] joins.
fn domain_conditions(root: &Term, written_poles: bool, context: &mut Context) -> Result<Term> {
    let mut steps = vec![DomainStep::Visit(root.clone())];
    let mut vals: Vec<Term> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            DomainStep::Visit(node) => {
                context.charge(REFINE_CHARGE)?;
                if written_poles
                    && (!node.has_negative_power()
                        || matches!(
                            node.as_condition(),
                            Some((CondShape::And | CondShape::Or, _))
                        )
                        || matches!(node.as_call(), Some("derivative" | "substitute")))
                {
                    vals.push(Term::truth(true, context)?);
                    continue;
                }
                match node.kind() {
                    TermKind::Number | TermKind::Constant | TermKind::Symbol => {
                        vals.push(Term::truth(true, context)?);
                    }
                    TermKind::Power => {
                        let Some((base, exp)) = node.as_power() else {
                            return Err(domain::internal("power term without base and exponent"));
                        };
                        let extra = if exp < 0
                            && !matches!(base.kind(), TermKind::Number | TermKind::Constant)
                        {
                            let zero = Term::number(Rational::from(0_i64), context)?;
                            Some(Term::comparison(Relation::Ne, base, &zero, context)?)
                        } else {
                            None
                        };
                        steps.push(DomainStep::FinishCombine { extra, count: 1 });
                        steps.push(DomainStep::Visit(base.clone()));
                    }
                    TermKind::Product | TermKind::Sum => {
                        let children = node.children();
                        if children.is_empty() {
                            vals.push(Term::truth(true, context)?);
                        } else {
                            steps.push(DomainStep::FinishCombine {
                                extra: None,
                                count: children.len(),
                            });
                            for child in children.iter().rev() {
                                steps.push(DomainStep::Visit(child.clone()));
                            }
                        }
                    }
                    TermKind::Call => match node.call_class() {
                        Some(CallClass::Registered) => {
                            let Some(head) = node.as_call() else {
                                return Err(domain::internal(
                                    "registered call term without head name",
                                ));
                            };
                            let Some(id) = registry::lookup(head.as_bytes()) else {
                                return Err(domain::internal(
                                    "registered call head missing from registry",
                                ));
                            };
                            let children = node.children();
                            let extra = if written_poles {
                                None
                            } else {
                                let record = registry::record(id);
                                Some(domain::call_domain(id, &record, children, context)?)
                            };
                            steps.push(DomainStep::FinishCombine {
                                extra,
                                count: children.len(),
                            });
                            for child in children.iter().rev() {
                                steps.push(DomainStep::Visit(child.clone()));
                            }
                        }
                        Some(CallClass::Formal) => {
                            let Some(head) = node.as_call() else {
                                return Err(domain::internal("formal call term without head name"));
                            };
                            if head == "piecewise" {
                                let children = node.children();
                                if children.len() != 3 {
                                    return Err(domain::internal(
                                        "piecewise call does not have 3 arguments",
                                    ));
                                }
                                steps.push(DomainStep::FinishPiecewise(children[0].clone()));
                                steps.push(DomainStep::Visit(children[2].clone()));
                                steps.push(DomainStep::Visit(children[1].clone()));
                                steps.push(DomainStep::Visit(children[0].clone()));
                            } else if head == "substitute" {
                                let children = node.children();
                                if children.len() < 3 || children.len() % 2 == 0 {
                                    return Err(domain::internal(
                                        "substitute call has malformed bindings",
                                    ));
                                }
                                let rhs_count = (children.len() - 1) / 2;
                                let def = Term::defined(&node, context)?;
                                steps.push(DomainStep::FinishCombine {
                                    extra: Some(def),
                                    count: rhs_count,
                                });
                                for idx in (2..children.len()).step_by(2).rev() {
                                    steps.push(DomainStep::Visit(children[idx].clone()));
                                }
                            } else {
                                vals.push(Term::defined(&node, context)?);
                            }
                        }
                        None => return Err(domain::internal("call term without call class")),
                    },
                    TermKind::Condition => {
                        let Some((shape, children)) = node.as_condition() else {
                            return Err(domain::internal("condition term without shape"));
                        };
                        match shape {
                            CondShape::Truth(_) | CondShape::Defined => {
                                vals.push(Term::truth(true, context)?);
                            }
                            CondShape::And | CondShape::Or => {
                                if children.is_empty() {
                                    vals.push(Term::truth(true, context)?);
                                } else {
                                    steps.push(DomainStep::FinishConnective {
                                        is_and: matches!(shape, CondShape::And),
                                        children: children.to_vec(),
                                    });
                                    for child in children.iter().rev() {
                                        steps.push(DomainStep::Visit(child.clone()));
                                    }
                                }
                            }
                            CondShape::Comparison(_) | CondShape::Predicate(_) | CondShape::Not => {
                                steps.push(DomainStep::FinishCombine {
                                    extra: None,
                                    count: children.len(),
                                });
                                for child in children.iter().rev() {
                                    steps.push(DomainStep::Visit(child.clone()));
                                }
                            }
                        }
                    }
                }
            }
            DomainStep::FinishCombine { extra, count } => {
                context.charge(REFINE_CHARGE)?;
                if vals.len() < count {
                    return Err(domain::internal(
                        "domain stack underflow in erased_term_domain",
                    ));
                }
                let start = vals.len() - count;
                let mut parts = Vec::with_capacity(count.saturating_add(1));
                for item in vals.drain(start..) {
                    context.charge(REFINE_CHARGE)?;
                    if domain::is_truth(&item) != Some(true) {
                        parts.push(item);
                    }
                }
                if let Some(cond) = extra
                    && domain::is_truth(&cond) != Some(true)
                {
                    parts.push(cond);
                }
                vals.push(domain::conjoin(&parts, context)?);
            }
            DomainStep::FinishPiecewise(cond) => {
                context.charge(REFINE_CHARGE)?;
                let Some(else_dom) = vals.pop() else {
                    return Err(domain::internal(
                        "missing else domain on erased_term_domain stack",
                    ));
                };
                let Some(then_dom) = vals.pop() else {
                    return Err(domain::internal(
                        "missing then domain on erased_term_domain stack",
                    ));
                };
                let Some(cond_dom) = vals.pop() else {
                    return Err(domain::internal(
                        "missing condition domain on erased_term_domain stack",
                    ));
                };
                let no_branch = domain::is_truth(&then_dom) == Some(true)
                    && domain::is_truth(&else_dom) == Some(true);
                if written_poles && no_branch {
                    vals.push(cond_dom);
                } else {
                    vals.push(domain::combine_piecewise_condition(
                        &cond_dom, &cond, &then_dom, &else_dom, context,
                    )?);
                }
            }
            DomainStep::FinishConnective { is_and, children } => {
                context.charge(REFINE_CHARGE)?;
                if vals.len() < children.len() {
                    return Err(domain::internal(
                        "domain stack underflow in erased_term_domain",
                    ));
                }
                let start = vals.len() - children.len();
                let doms: Vec<Term> = vals.drain(start..).collect();
                let mut all_true = true;
                for dom in &doms {
                    context.charge(REFINE_CHARGE)?;
                    if domain::is_truth(dom) != Some(true) {
                        all_true = false;
                    }
                }
                if all_true {
                    vals.push(Term::truth(true, context)?);
                } else {
                    let mut disjuncts = Vec::with_capacity(children.len().saturating_add(1));
                    let mut all_doms = Vec::with_capacity(children.len());
                    for (child, dom) in children.into_iter().zip(doms) {
                        context.charge(REFINE_CHARGE)?;
                        let guard = if is_and {
                            Term::not(&child, context)?
                        } else {
                            child
                        };
                        disjuncts.push(Term::and(&[guard, dom.clone()], context)?);
                        all_doms.push(dom);
                    }
                    disjuncts.push(domain::conjoin(&all_doms, context)?);
                    vals.push(Term::or(&disjuncts, context)?);
                }
            }
        }
    }

    if vals.len() != 1 {
        return Err(domain::internal(
            "erased_term_domain stack did not produce a single root condition",
        ));
    }
    vals.pop()
        .ok_or_else(|| domain::internal("missing root erased domain"))
}

/// Combines refined connective children with strong Kleene folding and, for
/// `or`, sound bivalent definedness folding.
fn finish_connective(
    is_and: bool,
    items: Vec<RefinedNode>,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<RefinedNode> {
    finish_connective_tracked(is_and, items, scope, true, context)
}

/// Combines refined connective children with optional `refine_counters` tracking.
fn finish_connective_tracked(
    is_and: bool,
    items: Vec<RefinedNode>,
    scope: &Assumptions,
    track: bool,
    context: &mut Context,
) -> Result<RefinedNode> {
    let mut terms = Vec::with_capacity(items.len());
    let mut all_extra_empty = true;
    let absorbing = !is_and;
    let mut unconditionally_absorbed = false;

    for item in &items {
        context.charge(REFINE_CHARGE)?;
        terms.push(item.term.clone());
        if !item.extra_conds.is_empty() {
            all_extra_empty = false;
        } else if domain::is_truth(&item.term) == Some(absorbing) {
            unconditionally_absorbed = true;
        }
    }

    let mut combined = if is_and {
        absorb_and_or(Term::and(&terms, context)?, context)?
    } else {
        Term::or(&terms, context)?
    };
    if !is_and {
        combined = fold_bivalent_or(scope, combined, track, context)?;
    }

    if all_extra_empty || unconditionally_absorbed {
        return Ok(RefinedNode {
            term: combined,
            extra_conds: Vec::new(),
        });
    }

    let mut disjuncts = Vec::with_capacity(items.len().saturating_add(1));
    let mut all_conds = Vec::with_capacity(items.len());
    for item in items {
        context.charge(REFINE_CHARGE)?;
        let dom = domain::conjoin(&item.extra_conds, context)?;
        let guard = if is_and {
            Term::not(&item.term, context)?
        } else {
            item.term
        };
        disjuncts.push(Term::and(&[guard, dom.clone()], context)?);
        all_conds.push(dom);
    }
    disjuncts.push(domain::conjoin(&all_conds, context)?);
    let cond_dom = Term::or(&disjuncts, context)?;
    let extra_conds = if domain::is_truth(&cond_dom) == Some(true) {
        Vec::new()
    } else {
        vec![cond_dom]
    };
    Ok(RefinedNode {
        term: combined,
        extra_conds,
    })
}

/// Applies the strong-Kleene lattice absorption law
/// `and(..., p, ..., or(..., p, ...)) -> and(..., p, ...)`, which holds
/// unconditionally over `{true, false, undefined}`.
fn absorb_and_or(cond: Term, context: &mut Context) -> Result<Term> {
    let Some((CondShape::And, children)) = cond.as_condition() else {
        return Ok(cond);
    };
    let mut kept = Vec::with_capacity(children.len());
    let mut dropped = false;
    for (idx, child) in children.iter().enumerate() {
        context.charge(REFINE_CHARGE)?;
        let mut absorbed = false;
        if let Some((CondShape::Or, disjuncts)) = child.as_condition() {
            for (other_idx, other) in children.iter().enumerate() {
                context.charge(REFINE_CHARGE)?;
                if other_idx == idx {
                    continue;
                }
                if or_contains_conjunct(disjuncts, other, context)? {
                    absorbed = true;
                    break;
                }
            }
        }
        if absorbed {
            dropped = true;
        } else {
            kept.push(child.clone());
        }
    }
    if !dropped {
        return Ok(cond);
    }
    domain::conjoin(&kept, context)
}

/// Returns `true` when `other` (either a single disjunct or a strictly smaller
/// nested `Or` flattened into `disjuncts`) is subsumed by `disjuncts`, so that
/// `and(other, or(disjuncts...))` absorbs to `other` in strong Kleene logic.
fn or_contains_conjunct(disjuncts: &[Term], other: &Term, context: &mut Context) -> Result<bool> {
    if let Some((CondShape::Or, other_disjuncts)) = other.as_condition() {
        if other_disjuncts.is_empty() || other_disjuncts.len() >= disjuncts.len() {
            return Ok(false);
        }
        for sub in other_disjuncts {
            if !contains_sorted_term(disjuncts, sub, context)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    contains_sorted_term(disjuncts, other, context)
}

/// Folds `or(..., c, ..., not(c), ...)` to `true` when `c` is a bivalent,
/// domain-total atomic comparison or property predicate.
fn fold_bivalent_or(
    scope: &Assumptions,
    cond: Term,
    track: bool,
    context: &mut Context,
) -> Result<Term> {
    let Some((CondShape::Or, ops)) = cond.as_condition() else {
        return Ok(cond);
    };
    for op in ops {
        context.charge(REFINE_CHARGE)?;
        if let Some((CondShape::Not, children)) = op.as_condition()
            && let Some(inner) = children.first()
            && is_candidate_bivalent_atom(inner)
            && contains_sorted_term(ops, inner, context)?
            && is_bivalent_defined_atom(scope, inner, track, context)?
        {
            return Term::truth(true, context);
        }
    }
    Ok(cond)
}

/// Whether `term` is an atomic comparison or property predicate eligible for
/// bivalent definedness folding.
fn is_candidate_bivalent_atom(term: &Term) -> bool {
    matches!(
        term.as_condition(),
        Some((CondShape::Comparison(_) | CondShape::Predicate(_), _))
    )
}

/// Binary searches the sorted slice `ops` for a term structurally equal to
/// `target`.
fn contains_sorted_term(ops: &[Term], target: &Term, context: &mut Context) -> Result<bool> {
    let mut lo: usize = 0;
    let mut hi: usize = ops.len();
    while lo < hi {
        context.charge(REFINE_CHARGE)?;
        let mid = lo + (hi - lo) / 2;
        match ops[mid].compare(target, context)? {
            Ordering::Equal => return Ok(true),
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
        }
    }
    Ok(false)
}

/// Returns `true` when `atom` is bivalent and unconditionally defined under
/// `scope`:
/// - an atomic order comparison (`<`, `<=`, `>`, `>=`) whose operands are both
///   domain-total and proved `Real` under `scope`, or
/// - an atomic `==`, `!=`, or `is_<prop>` whose operands are domain-total.
fn is_bivalent_defined_atom(
    scope: &Assumptions,
    atom: &Term,
    track: bool,
    context: &mut Context,
) -> Result<bool> {
    let Some((shape, children)) = atom.as_condition() else {
        return Ok(false);
    };
    match shape {
        CondShape::Comparison(relation) => {
            if children.len() != 2 {
                return Ok(false);
            }
            let lhs = &children[0];
            let rhs = &children[1];
            if !is_domain_total(lhs, track, context)? || !is_domain_total(rhs, track, context)? {
                return Ok(false);
            }
            if matches!(
                relation,
                Relation::Lt | Relation::Le | Relation::Gt | Relation::Ge
            ) {
                let lhs_real = query_property_tracked(scope, lhs, Property::Real, track, context)?
                    == (Truth::True, Evidence::Proved);
                if !lhs_real {
                    return Ok(false);
                }
                let rhs_real = query_property_tracked(scope, rhs, Property::Real, track, context)?
                    == (Truth::True, Evidence::Proved);
                return Ok(rhs_real);
            }
            Ok(true)
        }
        CondShape::Predicate(_) => {
            let Some(operand) = children.first() else {
                return Ok(false);
            };
            is_domain_total(operand, track, context)
        }
        _ => Ok(false),
    }
}

/// Untracked wrapper around [`is_domain_total`] for callers outside
/// `FunctionValue::refine`.
pub(super) fn is_domain_total_untracked(root: &Term, context: &mut Context) -> Result<bool> {
    is_domain_total(root, false, context)
}

/// Iteratively checks whether every node of `root` has a trivial (`Total`)
/// domain obligation: no negative-exponent power, no registered call with
/// `registry::items(id).domain != FunctionDomain::Total`, and no formal call.
fn is_domain_total(root: &Term, track: bool, context: &mut Context) -> Result<bool> {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        context.charge(REFINE_CHARGE)?;
        match node.kind() {
            TermKind::Number | TermKind::Constant | TermKind::Symbol => {}
            TermKind::Power => {
                let Some((base, exp)) = node.as_power() else {
                    return Err(domain::internal("power term without base and exponent"));
                };
                if exp < 0 {
                    return Ok(false);
                }
                stack.push(base);
            }
            TermKind::Product => {
                let Some((_, factors)) = node.as_product() else {
                    return Err(domain::internal("product term without factors"));
                };
                for factor in factors.iter().rev() {
                    stack.push(factor);
                }
            }
            TermKind::Sum => {
                let Some((_, _, cores)) = node.as_sum() else {
                    return Err(domain::internal("sum term without cores"));
                };
                for core in cores.iter().rev() {
                    stack.push(core);
                }
            }
            TermKind::Call => {
                if node.call_class() != Some(CallClass::Registered) {
                    return Ok(false);
                }
                let Some(head) = node.as_call() else {
                    return Err(domain::internal("registered call term without head name"));
                };
                let Some(id) = registry::lookup(head.as_bytes()) else {
                    return Ok(false);
                };
                if read_items_tracked(id, track).domain != FunctionDomain::Total {
                    return Ok(false);
                }
                for arg in node.children().iter().rev() {
                    stack.push(arg);
                }
            }
            TermKind::Condition => return Ok(false),
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Sound comparison decision under Assumptions

/// Decides `lhs relation rhs` under `scope`, returning `Some(true)` if proved,
/// `Some(false)` if refuted, and `None` otherwise.
fn decide_comparison(
    scope: &Assumptions,
    relation: Relation,
    lhs: &Term,
    rhs: &Term,
    context: &mut Context,
) -> Result<Option<bool>> {
    decide_comparison_tracked(scope, relation, lhs, rhs, true, context)
}

/// Decides `lhs relation rhs` under `scope` with optional counter tracking.
fn decide_comparison_tracked(
    scope: &Assumptions,
    relation: Relation,
    lhs: &Term,
    rhs: &Term,
    track: bool,
    context: &mut Context,
) -> Result<Option<bool>> {
    if let (Some(a), Some(b)) = (lhs.as_number(), rhs.as_number()) {
        let ord = a.compare(b, context)?;
        return Ok(Some(eval_relation(relation, ord)));
    }
    if let Some(c) = rhs.as_number() {
        return decide_term_vs_rational(scope, relation, lhs, c, track, context);
    }
    if let Some(c) = lhs.as_number() {
        return decide_term_vs_rational(scope, flip_relation(relation), rhs, c, track, context);
    }
    Ok(None)
}

/// Decides `u relation c` for an arbitrary value term `u` and exact rational
/// constant `c` under `scope`.
fn decide_term_vs_rational(
    scope: &Assumptions,
    relation: Relation,
    u: &Term,
    c: &Rational,
    track: bool,
    context: &mut Context,
) -> Result<Option<bool>> {
    match relation {
        Relation::Eq | Relation::Ne => {
            let is_eq = matches!(relation, Relation::Eq);
            if c.is_zero() {
                let (truth, _) = if is_eq {
                    query_property_tracked(scope, u, Property::Zero, track, context)?
                } else {
                    query_property_tracked(scope, u, Property::Nonzero, track, context)?
                };
                if let Some(decided) = truth_to_bool(truth) {
                    return Ok(Some(decided));
                }
                if is_registry_range_nonzero(u, track) {
                    return Ok(Some(!is_eq));
                }
                return Ok(None);
            }
            if c.is_positive() {
                if query_property_tracked(scope, u, Property::Positive, track, context)?
                    == (Truth::False, Evidence::Refuted)
                {
                    return Ok(Some(!is_eq));
                }
            } else if query_property_tracked(scope, u, Property::Negative, track, context)?
                == (Truth::False, Evidence::Refuted)
            {
                return Ok(Some(!is_eq));
            }
            if !c.is_integer()
                && query_property_tracked(scope, u, Property::Integer, track, context)?
                    == (Truth::True, Evidence::Proved)
            {
                return Ok(Some(!is_eq));
            }
            Ok(None)
        }
        Relation::Lt | Relation::Le | Relation::Gt | Relation::Ge => {
            // Order comparisons are defined only when `u` is proved Real.
            if query_property_tracked(scope, u, Property::Real, track, context)?
                != (Truth::True, Evidence::Proved)
            {
                return Ok(None);
            }
            if query_property_tracked(scope, u, Property::Zero, track, context)?
                == (Truth::True, Evidence::Proved)
            {
                let ord = Rational::from(0_i64).compare(c, context)?;
                return Ok(Some(eval_relation(relation, ord)));
            }
            if query_property_tracked(scope, u, Property::Positive, track, context)?
                == (Truth::True, Evidence::Proved)
            {
                return decide_positive_vs_rational(scope, relation, u, c, track, context);
            }
            if query_property_tracked(scope, u, Property::Nonnegative, track, context)?
                == (Truth::True, Evidence::Proved)
            {
                return Ok(decide_nonnegative_vs_rational(relation, c));
            }
            if query_property_tracked(scope, u, Property::Negative, track, context)?
                == (Truth::True, Evidence::Proved)
            {
                return decide_negative_vs_rational(scope, relation, u, c, track, context);
            }
            if query_property_tracked(scope, u, Property::Nonpositive, track, context)?
                == (Truth::True, Evidence::Proved)
            {
                return Ok(decide_nonpositive_vs_rational(relation, c));
            }
            Ok(None)
        }
    }
}

/// Returns `true` when `u = f(g(v))` is guaranteed nonzero solely from the
/// registry's `zeros_and_poles` and `principal_range` slots (specifically when
/// `f` has zeros only at odd multiples of $\pi/2$ and `g` maps its domain into
/// the open interval $(-\pi/2, \pi/2)$).
///
/// The caller preserves all domain obligations of `u` (including `g(v)` and
/// any nested subterms of `v`) via [`erased_term_domain`].
fn is_registry_range_nonzero(u: &Term, track: bool) -> bool {
    if u.kind() != TermKind::Call || u.call_class() != Some(CallClass::Registered) {
        return false;
    }
    let Some(outer_head) = u.as_call() else {
        return false;
    };
    let Some(outer_id) = registry::lookup(outer_head.as_bytes()) else {
        return false;
    };
    let outer_items = read_items_tracked(outer_id, track);
    if outer_items.zeros_and_poles != FunctionZerosAndPoles::OddHalfPiMultiples {
        return false;
    }
    let Some(arg) = u.children().first() else {
        return false;
    };
    if arg.kind() != TermKind::Call || arg.call_class() != Some(CallClass::Registered) {
        return false;
    }
    let Some(inner_head) = arg.as_call() else {
        return false;
    };
    let Some(inner_id) = registry::lookup(inner_head.as_bytes()) else {
        return false;
    };
    let inner_items = read_items_tracked(inner_id, track);
    inner_items.principal_range == FunctionRange::OpenHalfPi
}

/// Decides `u relation c` when `u` is proved `Positive` ($u > 0$).
fn decide_positive_vs_rational(
    scope: &Assumptions,
    relation: Relation,
    u: &Term,
    c: &Rational,
    track: bool,
    context: &mut Context,
) -> Result<Option<bool>> {
    if !c.is_positive() {
        return Ok(Some(eval_relation(relation, Ordering::Greater)));
    }
    if query_property_tracked(scope, u, Property::Integer, track, context)?
        == (Truth::True, Evidence::Proved)
    {
        let ord = c.compare(&Rational::from(1_i64), context)?;
        return Ok(match ord {
            Ordering::Less => Some(eval_relation(relation, Ordering::Greater)),
            Ordering::Equal => match relation {
                Relation::Ge => Some(true),
                Relation::Lt => Some(false),
                _ => None,
            },
            Ordering::Greater => None,
        });
    }
    Ok(None)
}

/// Decides `u relation c` when `u` is proved `Nonnegative` ($u \ge 0$).
fn decide_nonnegative_vs_rational(relation: Relation, c: &Rational) -> Option<bool> {
    if c.is_negative() {
        Some(eval_relation(relation, Ordering::Greater))
    } else if c.is_zero() {
        match relation {
            Relation::Ge => Some(true),
            Relation::Lt => Some(false),
            _ => None,
        }
    } else {
        None
    }
}

/// Decides `u relation c` when `u` is proved `Negative` ($u < 0$).
fn decide_negative_vs_rational(
    scope: &Assumptions,
    relation: Relation,
    u: &Term,
    c: &Rational,
    track: bool,
    context: &mut Context,
) -> Result<Option<bool>> {
    if !c.is_negative() {
        return Ok(Some(eval_relation(relation, Ordering::Less)));
    }
    if query_property_tracked(scope, u, Property::Integer, track, context)?
        == (Truth::True, Evidence::Proved)
    {
        let ord = c.compare(&Rational::from(-1_i64), context)?;
        return Ok(match ord {
            Ordering::Greater => Some(eval_relation(relation, Ordering::Less)),
            Ordering::Equal => match relation {
                Relation::Le => Some(true),
                Relation::Gt => Some(false),
                _ => None,
            },
            Ordering::Less => None,
        });
    }
    Ok(None)
}

/// Decides `u relation c` when `u` is proved `Nonpositive` ($u \le 0$).
fn decide_nonpositive_vs_rational(relation: Relation, c: &Rational) -> Option<bool> {
    if c.is_positive() {
        Some(eval_relation(relation, Ordering::Less))
    } else if c.is_zero() {
        match relation {
            Relation::Le => Some(true),
            Relation::Gt => Some(false),
            _ => None,
        }
    } else {
        None
    }
}

/// Flips `c relation u` into the equivalent relation for `u flipped c`.
const fn flip_relation(relation: Relation) -> Relation {
    match relation {
        Relation::Eq => Relation::Eq,
        Relation::Ne => Relation::Ne,
        Relation::Lt => Relation::Gt,
        Relation::Le => Relation::Ge,
        Relation::Gt => Relation::Lt,
        Relation::Ge => Relation::Le,
    }
}

/// Evaluates `relation` against a known `Ordering`.
const fn eval_relation(relation: Relation, ord: Ordering) -> bool {
    match relation {
        Relation::Eq => matches!(ord, Ordering::Equal),
        Relation::Ne => !matches!(ord, Ordering::Equal),
        Relation::Lt => matches!(ord, Ordering::Less),
        Relation::Le => !matches!(ord, Ordering::Greater),
        Relation::Gt => matches!(ord, Ordering::Greater),
        Relation::Ge => !matches!(ord, Ordering::Less),
    }
}

/// Converts a three-valued [`Truth`] into `Some(bool)` when decided.
const fn truth_to_bool(truth: Truth) -> Option<bool> {
    match truth {
        Truth::True => Some(true),
        Truth::False => Some(false),
        Truth::Unknown => None,
    }
}

// ---------------------------------------------------------------------------
// Stack helpers

/// Pops one `RefinedNode` from `results`.
fn pop_one(results: &mut Vec<RefinedNode>) -> Result<RefinedNode> {
    results
        .pop()
        .ok_or_else(|| domain::internal("missing operand on refinement stack"))
}

/// Pops `count` `RefinedNode`s from `results`, preserving left-to-right order.
fn pop_n(results: &mut Vec<RefinedNode>, count: usize) -> Result<Vec<RefinedNode>> {
    if results.len() < count {
        return Err(domain::internal("underflow on refinement stack"));
    }
    let start = results.len() - count;
    Ok(results.drain(start..).collect())
}

#[cfg(test)]
pub(crate) fn refine_registry_items_count() -> u64 {
    refine_counters::registry_items_count()
}

#[cfg(test)]
pub(crate) fn refine_registry_identity_count() -> u64 {
    refine_counters::registry_identity_count()
}

#[cfg(test)]
pub(crate) fn refine_assumptions_query_count() -> u64 {
    refine_counters::assumptions_query_count()
}

#[cfg(test)]
pub(crate) fn reset_refine_counters() {
    refine_counters::reset();
}

#[cfg(test)]
mod refine_counters {
    use std::cell::Cell;

    thread_local! {
        static REGISTRY_ITEMS_COUNT: Cell<u64> = const { Cell::new(0) };
        static REGISTRY_IDENTITY_COUNT: Cell<u64> = const { Cell::new(0) };
        static ASSUMPTIONS_QUERY_COUNT: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record_registry_items() {
        REGISTRY_ITEMS_COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    pub(super) fn record_registry_identity() {
        REGISTRY_IDENTITY_COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    pub(super) fn record_assumptions_query() {
        ASSUMPTIONS_QUERY_COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    pub(super) fn registry_items_count() -> u64 {
        REGISTRY_ITEMS_COUNT.with(Cell::get)
    }

    pub(super) fn registry_identity_count() -> u64 {
        REGISTRY_IDENTITY_COUNT.with(Cell::get)
    }

    pub(super) fn assumptions_query_count() -> u64 {
        ASSUMPTIONS_QUERY_COUNT.with(Cell::get)
    }

    pub(super) fn reset() {
        REGISTRY_ITEMS_COUNT.with(|count| count.set(0));
        REGISTRY_IDENTITY_COUNT.with(|count| count.set(0));
        ASSUMPTIONS_QUERY_COUNT.with(|count| count.set(0));
    }
}
