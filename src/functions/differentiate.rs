//! Iterative, registry-driven symbolic differentiation for [`FunctionValue`].
//!
//! Dispatches every registered function's derivative formula and region rule
//! exclusively through [`registry::record`] and [`registry::items`] via a single
//! reader helper (`read_derivative_slots`), with zero separate per-function
//! tables and zero native recursion over term or condition trees. Conditions are
//! simplified strictly via [`super::refine::simplify_condition_only`] so
//! differentiation never invokes [`FunctionValue::refine`]'s value-rewriting
//! rules.

use std::cmp::Ordering;

use crate::assumptions::{Assumptions, Property};
use crate::number::{Integer, Rational};
use crate::registry::{
    self, FunctionCut, FunctionDerivative, FunctionId, FunctionRecord, FunctionRegion,
    FunctionRole, FunctionSupport,
};
use crate::term::{CallClass, CondShape, Relation, Term, TermKind};
use crate::{Context, Error, Evidence, FaultKind, LimitField, Result, Truth};

use super::FunctionValue;
use super::domain;
use super::refine;
use super::witness;

/// Work units charged per traversal or differentiation step.
const DIFF_CHARGE: u64 = 1;

/// Single registry reader for derivative and region slots, recording per-slot
/// hits under `#[cfg(test)]`.
fn read_derivative_slots(id: FunctionId) -> (FunctionDerivative, FunctionRegion) {
    #[cfg(test)]
    differentiate_counters::record(id);
    let items = registry::items(id);
    (items.derivative, items.region)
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

/// Builds a canonical registered call using the name from `registry::record(id)`.
fn call_registered(id: FunctionId, args: &[Term], context: &mut Context) -> Result<Term> {
    let record = registry::record(id);
    let name = record_name(&record)?;
    Term::call(name, args, context)
}

/// Locates the argument with `target` role by scanning `record.roles[..record.arity]`.
fn role_arg<'a>(
    record: &FunctionRecord,
    args: &'a [Term],
    target: FunctionRole,
) -> Result<&'a Term> {
    optional_role_arg(record, args, target)?
        .ok_or_else(|| domain::internal("function registry record missing expected argument role"))
}

/// Optionally locates the argument with `target` role in `record.roles[..record.arity]`.
fn optional_role_arg<'a>(
    record: &FunctionRecord,
    args: &'a [Term],
    target: FunctionRole,
) -> Result<Option<&'a Term>> {
    let limit = record.arity.min(record.roles.len());
    let mut index = 0;
    while index < limit {
        if record.roles[index] == target {
            let arg = args
                .get(index)
                .ok_or_else(|| domain::internal("call arguments shorter than registry role"))?;
            return Ok(Some(arg));
        }
        index += 1;
    }
    Ok(None)
}

/// Classification of a `rootn` degree argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LiteralPositiveDegree {
    /// Exact literal `1`.
    One,
    /// Exact literal integer `n >= 2` fitting in `u64`.
    Small(u64),
    /// Exact literal positive integer exceeding `u64::MAX`.
    ExceedsU64,
}

/// Classifies `term` if it is an exact literal positive integer `>= 1`.
fn classify_literal_positive_degree(term: &Term) -> Option<LiteralPositiveDegree> {
    let q = term.as_number()?;
    if !q.is_integer() || !q.is_positive() {
        return None;
    }
    match q.numerator().magnitude_u64() {
        Some(1) => Some(LiteralPositiveDegree::One),
        Some(n) => Some(LiteralPositiveDegree::Small(n)),
        None => Some(LiteralPositiveDegree::ExceedsU64),
    }
}

/// Returns `true` if `root` contains any formal `piecewise` call anywhere in
/// its value tree, using an explicit heap stack.
fn contains_piecewise(root: &Term, context: &mut Context) -> Result<bool> {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        context.charge(DIFF_CHARGE)?;
        if !node.has_negative_power() {
            continue;
        }
        match node.kind() {
            TermKind::Number | TermKind::Constant | TermKind::Symbol | TermKind::Condition => {}
            TermKind::Power => {
                let Some((base, _)) = node.as_power() else {
                    return Err(domain::internal("power term without base"));
                };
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
            TermKind::Call => match node.call_class() {
                Some(CallClass::Registered) => {
                    for arg in node.children().iter().rev() {
                        stack.push(arg);
                    }
                }
                Some(CallClass::Formal) => {
                    if node.as_call() == Some("piecewise") && node.children().len() == 3 {
                        return Ok(true);
                    }
                }
                None => return Err(domain::internal("call term without call class")),
            },
        }
    }
    Ok(false)
}

/// One step on the explicit heap stack of [`erased_negative_base_domain`].
enum NegDomainStep<'a> {
    Visit(&'a Term),
    FinishConjoin { extra: Option<Term>, count: usize },
    FinishPiecewise { guard: &'a Term, guard_cond: Term },
}

/// Iteratively extracts the negative-exponent domain obligations (including
/// branch-scoped `piecewise` negative bases) of an annihilated value term.
fn erased_negative_base_domain(root: &Term, context: &mut Context) -> Result<Term> {
    let mut steps = vec![NegDomainStep::Visit(root)];
    let mut vals: Vec<Term> = Vec::new();

    while let Some(step) = steps.pop() {
        context.charge(DIFF_CHARGE)?;
        match step {
            NegDomainStep::Visit(node) => {
                if !node.has_negative_power() {
                    vals.push(Term::truth(true, context)?);
                    continue;
                }
                match node.kind() {
                    TermKind::Number
                    | TermKind::Constant
                    | TermKind::Symbol
                    | TermKind::Condition => {
                        vals.push(Term::truth(true, context)?);
                    }
                    TermKind::Power => {
                        let Some((base, exp)) = node.as_power() else {
                            return Err(domain::internal("power term without parts"));
                        };
                        let extra = if exp < 0 && base.kind() != TermKind::Constant {
                            let zero = Term::number(Rational::from(0_i64), context)?;
                            Some(Term::comparison(Relation::Ne, base, &zero, context)?)
                        } else {
                            None
                        };
                        steps.push(NegDomainStep::FinishConjoin { extra, count: 1 });
                        steps.push(NegDomainStep::Visit(base));
                    }
                    TermKind::Product => {
                        let Some((_, factors)) = node.as_product() else {
                            return Err(domain::internal("product term without factors"));
                        };
                        steps.push(NegDomainStep::FinishConjoin {
                            extra: None,
                            count: factors.len(),
                        });
                        for factor in factors.iter().rev() {
                            steps.push(NegDomainStep::Visit(factor));
                        }
                    }
                    TermKind::Sum => {
                        let Some((_, _, cores)) = node.as_sum() else {
                            return Err(domain::internal("sum term without cores"));
                        };
                        steps.push(NegDomainStep::FinishConjoin {
                            extra: None,
                            count: cores.len(),
                        });
                        for core in cores.iter().rev() {
                            steps.push(NegDomainStep::Visit(core));
                        }
                    }
                    TermKind::Call => match node.call_class() {
                        Some(CallClass::Registered) => {
                            let args = node.children();
                            steps.push(NegDomainStep::FinishConjoin {
                                extra: None,
                                count: args.len(),
                            });
                            for arg in args.iter().rev() {
                                steps.push(NegDomainStep::Visit(arg));
                            }
                        }
                        Some(CallClass::Formal) => {
                            if node.as_call() == Some("piecewise") && node.children().len() == 3 {
                                let guard = &node.children()[0];
                                let then_b = &node.children()[1];
                                let else_b = &node.children()[2];
                                let guard_conds = domain::strict_neg_base_conds(guard, context)?;
                                let guard_cond = domain::conjoin(&guard_conds, context)?;
                                steps.push(NegDomainStep::FinishPiecewise { guard, guard_cond });
                                steps.push(NegDomainStep::Visit(else_b));
                                steps.push(NegDomainStep::Visit(then_b));
                            } else {
                                vals.push(Term::truth(true, context)?);
                            }
                        }
                        None => return Err(domain::internal("call term without call class")),
                    },
                }
            }
            NegDomainStep::FinishConjoin { extra, count } => {
                if vals.len() < count {
                    return Err(domain::internal("underflow in erased_negative_base_domain"));
                }
                let start = vals.len() - count;
                let mut parts = Vec::with_capacity(count.saturating_add(1));
                for item in vals.drain(start..) {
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
            NegDomainStep::FinishPiecewise { guard, guard_cond } => {
                let Some(else_dom) = vals.pop() else {
                    return Err(domain::internal(
                        "missing else domain in erased_negative_base_domain",
                    ));
                };
                let Some(then_dom) = vals.pop() else {
                    return Err(domain::internal(
                        "missing then domain in erased_negative_base_domain",
                    ));
                };
                let combined = domain::combine_piecewise_condition(
                    &guard_cond,
                    guard,
                    &then_dom,
                    &else_dom,
                    context,
                )?;
                vals.push(combined);
            }
        }
    }

    if vals.len() != 1 {
        return Err(domain::internal(
            "erased_negative_base_domain did not produce a single condition",
        ));
    }
    vals.pop()
        .ok_or_else(|| domain::internal("missing root in erased_negative_base_domain"))
}

/// Computes `b != 0` conditions for strict negative-exponent bases present in
/// `before` that no longer appear in `after`.
fn dropped_negative_base_conds(
    before: &Term,
    after: &Term,
    context: &mut Context,
) -> Result<Vec<Term>> {
    if !before.has_negative_power() {
        return Ok(Vec::new());
    }
    let pre_bases = witness::strict_negative_bases(std::slice::from_ref(before), context)?;
    if pre_bases.is_empty() {
        return Ok(Vec::new());
    }
    let post_bases = witness::strict_negative_bases(std::slice::from_ref(after), context)?;
    let dropped = witness::subtract_sorted_terms(&pre_bases, &post_bases, context)?;
    domain::nonzero_conditions(&dropped, context)
}

/// Conjoins any dropped strict negative-exponent base conditions from `before`
/// into `diff.cond`.
fn preserve_dropped_bases(
    before: &Term,
    diff: &mut DiffResult,
    context: &mut Context,
) -> Result<()> {
    let dropped = dropped_negative_base_conds(before, &diff.term, context)?;
    if dropped.is_empty() {
        return Ok(());
    }
    let mut parts = Vec::with_capacity(dropped.len().saturating_add(1));
    if domain::is_truth(&diff.cond) != Some(true) {
        parts.push(diff.cond.clone());
    }
    parts.extend(dropped);
    diff.cond = domain::conjoin(&parts, context)?;
    Ok(())
}

/// Differentiates `value` with respect to `variable` `order` times.
pub(super) fn differentiate(
    value: &FunctionValue,
    variable: &str,
    order: u64,
    context: &mut Context,
) -> Result<FunctionValue> {
    crate::term::check_name(variable)?;
    context.check(LimitField::Exponent, order)?;
    context.charge(DIFF_CHARGE)?;

    if order == 0 {
        return value.with_assumptions(value.assumptions().clone(), context);
    }

    let scope = value.assumptions();
    let var_term = Term::symbol(variable, context)?;
    let (mut current_term, mut current_cond) = if value.separated || !value.holds_scoped_call() {
        (value.term().clone(), value.condition().clone())
    } else {
        witness::separate_witnesses(value, context)?
    };

    let mut step_index: u64 = 0;
    while step_index < order {
        context.charge(DIFF_CHARGE)?;
        current_cond = refine::simplify_condition_only(&current_cond, scope, context)?;
        if domain::is_truth(&current_cond) == Some(false) {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "the domain condition is false before differentiation",
            ));
        }

        let assump_int = assumption_interior(scope, &var_term, context)?;
        let dom_int = domain_interior(&current_cond, variable, &var_term, scope, context)?;
        let raw_guard = domain::conjoin(&[assump_int, dom_int], context)?;
        let interior_guard = refine::simplify_condition_only(&raw_guard, scope, context)?;
        let interior_guard = without_known(interior_guard, &current_cond, context)?;

        let (step_term, step_cond) = if domain::is_truth(&interior_guard) == Some(false) {
            let formal = formal_derivative(&current_term, variable, context)?;
            let formal_cond = Term::defined(&formal, context)?;
            (formal, formal_cond)
        } else {
            let mut levels = Levels::default();
            let known = levels.add(&current_cond, false, None);
            let known = levels.add(&interior_guard, false, known);
            let known = (&mut levels, known);
            let diff = diff_term(&current_term, known, variable, &var_term, scope, context)?;
            if domain::is_truth(&interior_guard) == Some(true) {
                (diff.term, diff.cond)
            } else {
                let formal = formal_derivative(&current_term, variable, context)?;
                let already_guarded = diff.term.call_class() == Some(CallClass::Formal)
                    && diff.term.as_call() == Some("piecewise")
                    && diff.term.children().len() == 3
                    && diff.term.children()[0].equals(&interior_guard, context)?
                    && diff.term.children()[2].equals(&formal, context)?;
                // Where both sides are the formal derivative of the whole, the guard
                // would only ask for a truth value of its own.
                let formal_cond = Term::defined(&formal, context)?;
                let formal_alone = diff.term.equals(&formal, context)?
                    && diff.cond.equals(&formal_cond, context)?;
                if already_guarded || formal_alone {
                    (diff.term, diff.cond)
                } else {
                    let true_cond = Term::truth(true, context)?;
                    let guarded_term =
                        Term::piecewise(&interior_guard, &diff.term, &formal, context)?;
                    let guarded_cond = domain::combine_piecewise_condition(
                        &true_cond,
                        &interior_guard,
                        &diff.cond,
                        &formal_cond,
                        context,
                    )?;
                    (guarded_term, guarded_cond)
                }
            }
        };

        let (clean_term, witness_cond) = witness::remove_negative_exponents(&step_term, context)?;
        let dropped_conds = dropped_negative_base_conds(&current_term, &clean_term, context)?;
        let mut cond_parts = Vec::with_capacity(dropped_conds.len().saturating_add(3));
        cond_parts.push(current_cond);
        if domain::is_truth(&step_cond) != Some(true) {
            cond_parts.push(step_cond);
        }
        if domain::is_truth(&witness_cond) != Some(true) {
            cond_parts.push(witness_cond);
        }
        cond_parts.extend(dropped_conds);
        let joined = domain::conjoin(&cond_parts, context)?;
        let simplified_cond = refine::simplify_condition_only(&joined, scope, context)?;
        if domain::is_truth(&simplified_cond) == Some(false) {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "the domain condition became false after differentiation",
            ));
        }

        current_term = clean_term;
        current_cond = simplified_cond;
        step_index += 1;
    }

    FunctionValue::separated(current_term, current_cond, scope.clone(), context)
}

/// Builds a formal derivative of `node` with respect to `variable`, incrementing
/// `k` to `k + 1` (checked against `LimitField::Exponent`) when `node` is
/// already `derivative(inner, v, k)` with `v == variable`.
pub(super) fn formal_derivative(
    node: &Term,
    variable: &str,
    context: &mut Context,
) -> Result<Term> {
    if let Some((inner, v, order_term)) = node.as_derivative()
        && v == variable
    {
        let Some(order_val) = order_term.as_number() else {
            return Err(domain::internal(
                "formal derivative order is not a rational number",
            ));
        };
        if !order_val.is_integer() || order_val.is_negative() {
            return Err(domain::internal(
                "formal derivative order is not a non-negative integer",
            ));
        }
        let next_int = order_val.numerator().add(&Integer::from(1_i64), context)?;
        let _ = crate::term::integer_exponent(&next_int, None, context)?;
        let next_order = Term::number(Rational::from(next_int), context)?;
        return Term::derivative(inner, variable, &next_order, context);
    }
    let one = Term::number(Rational::from(1_i64), context)?;
    Term::derivative(node, variable, &one, context)
}

/// Computes the topological interior guard of the assumption scope on
/// `var_term`:
/// - proved `Integer` (including `Zero`) -> `false` (discrete)
/// - proved `Positive` or `Negative` -> `true` (open half-line)
/// - proved `Nonnegative` -> `var > 0`
/// - proved `Nonpositive` -> `var < 0`
/// - otherwise -> `true`
pub(super) fn assumption_interior(
    scope: &Assumptions,
    var_term: &Term,
    context: &mut Context,
) -> Result<Term> {
    if scope.query(var_term, Property::Integer, context)? == (Truth::True, Evidence::Proved) {
        return Term::truth(false, context);
    }
    if scope.query(var_term, Property::Positive, context)? == (Truth::True, Evidence::Proved)
        || scope.query(var_term, Property::Negative, context)? == (Truth::True, Evidence::Proved)
    {
        return Term::truth(true, context);
    }
    if scope.query(var_term, Property::Nonnegative, context)? == (Truth::True, Evidence::Proved) {
        let zero = Term::number(Rational::from(0_i64), context)?;
        return Term::comparison(Relation::Gt, var_term, &zero, context);
    }
    if scope.query(var_term, Property::Nonpositive, context)? == (Truth::True, Evidence::Proved) {
        let zero = Term::number(Rational::from(0_i64), context)?;
        return Term::comparison(Relation::Lt, var_term, &zero, context);
    }
    Term::truth(true, context)
}

// ---------------------------------------------------------------------------
// Iterative free-variable dependence check (respecting `substitute` bindings)

/// One step on the explicit heap stack of [`term_depends`].
enum DependStep {
    Visit(Term),
    Unbind(usize),
}

/// Iteratively checks whether `variable` occurs free in `root` (a value or
/// condition term), skipping the variable slot of `derivative` and respecting
/// bound variables of `substitute`.
fn term_depends(root: &Term, variable: &str, context: &mut Context) -> Result<bool> {
    let mut stack = vec![DependStep::Visit(root.clone())];
    let mut bound: Vec<String> = Vec::new();
    let var_bytes = variable.as_bytes();

    while let Some(step) = stack.pop() {
        context.charge(DIFF_CHARGE)?;
        match step {
            DependStep::Unbind(count) => {
                bound.truncate(bound.len().saturating_sub(count));
            }
            DependStep::Visit(node) => match node.kind() {
                TermKind::Number | TermKind::Constant => {}
                TermKind::Symbol => {
                    let Some(name) = node.as_symbol() else {
                        return Err(domain::internal("symbol term without name"));
                    };
                    if name.as_bytes() == var_bytes {
                        let mut is_bound = false;
                        for b in bound.iter().rev() {
                            context.charge(DIFF_CHARGE)?;
                            if b.as_bytes() == var_bytes {
                                is_bound = true;
                                break;
                            }
                        }
                        if !is_bound {
                            return Ok(true);
                        }
                    }
                }
                TermKind::Power | TermKind::Product | TermKind::Sum | TermKind::Condition => {
                    for child in node.children().iter().rev() {
                        stack.push(DependStep::Visit(child.clone()));
                    }
                }
                TermKind::Call => {
                    if node.call_class() == Some(CallClass::Formal) {
                        let head = node.as_call();
                        let children = node.children();
                        if head == Some("derivative") && children.len() == 3 {
                            stack.push(DependStep::Visit(children[2].clone()));
                            stack.push(DependStep::Visit(children[0].clone()));
                        } else if head == Some("substitute")
                            && children.len() >= 3
                            && children.len() % 2 == 1
                        {
                            // Push binding RHS values under outer bindings first,
                            // then unbind, then visit target under inner bindings.
                            let mut idx = children.len();
                            while idx >= 3 {
                                idx -= 2;
                                stack.push(DependStep::Visit(children[idx + 1].clone()));
                            }
                            let count = (children.len() - 1) / 2;
                            stack.push(DependStep::Unbind(count));
                            stack.push(DependStep::Visit(children[0].clone()));
                            let mut b_idx = 1;
                            while b_idx + 1 < children.len() {
                                let Some(b_name) = children[b_idx].as_symbol() else {
                                    return Err(domain::internal(
                                        "substitute binding key is not a symbol",
                                    ));
                                };
                                bound.push(String::from(b_name));
                                b_idx += 2;
                            }
                        } else {
                            for child in children.iter().rev() {
                                stack.push(DependStep::Visit(child.clone()));
                            }
                        }
                    } else {
                        for child in node.children().iter().rev() {
                            stack.push(DependStep::Visit(child.clone()));
                        }
                    }
                }
            },
        }
    }
    Ok(false)
}

/// Alias of [`term_depends`] for condition terms.
fn cond_depends(cond: &Term, variable: &str, context: &mut Context) -> Result<bool> {
    term_depends(cond, variable, context)
}

// ---------------------------------------------------------------------------
// Iterative local continuity check

/// Iteratively checks whether `root` is locally continuous in `variable` on its
/// domain under `scope`, using an explicit heap stack.
fn is_locally_continuous(
    root: &Term,
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<bool> {
    let mut stack = vec![root];

    while let Some(node) = stack.pop() {
        context.charge(DIFF_CHARGE)?;
        match node.kind() {
            TermKind::Number | TermKind::Constant | TermKind::Symbol => {}
            TermKind::Sum => {
                let Some((_, _, cores)) = node.as_sum() else {
                    return Err(domain::internal("sum term without cores"));
                };
                for core in cores.iter().rev() {
                    stack.push(core);
                }
            }
            TermKind::Product => {
                let Some((_, factors)) = node.as_product() else {
                    return Err(domain::internal("product term without factors"));
                };
                for factor in factors.iter().rev() {
                    stack.push(factor);
                }
            }
            TermKind::Power => {
                let Some((base, _)) = node.as_power() else {
                    return Err(domain::internal("power term without base"));
                };
                stack.push(base);
            }
            TermKind::Call => {
                if !term_depends(node, variable, context)? {
                    continue;
                }
                match node.call_class() {
                    Some(CallClass::Registered) => {
                        let Some(head) = node.as_call() else {
                            return Err(domain::internal("registered call without head"));
                        };
                        let Some(id) = registry::lookup(head.as_bytes()) else {
                            return Err(domain::internal("registered call missing from registry"));
                        };
                        let record = registry::record(id);
                        let items = registry::items(id);
                        let args = node.children();
                        let u = role_arg(&record, args, FunctionRole::Operand)?;

                        let degree = if let Some(deg_term) =
                            optional_role_arg(&record, args, FunctionRole::Degree)?
                        {
                            if term_depends(deg_term, variable, context)? {
                                return Ok(false);
                            }
                            let Some(deg_val) = classify_literal_positive_degree(deg_term) else {
                                return Ok(false);
                            };
                            Some(deg_val)
                        } else {
                            None
                        };

                        let real_path = scope.query(var_term, Property::Real, context)?
                            == (Truth::True, Evidence::Proved)
                            && scope.query(u, Property::Real, context)?
                                == (Truth::True, Evidence::Proved);

                        match items.support {
                            FunctionSupport::Empty => {
                                return Err(domain::internal(
                                    "function registry record has empty support slot",
                                ));
                            }
                            FunctionSupport::Real => {
                                if !real_path {
                                    return Ok(false);
                                }
                            }
                            FunctionSupport::Complex => match items.cut {
                                FunctionCut::Empty => {
                                    return Err(domain::internal(
                                        "function registry record has empty cut slot",
                                    ));
                                }
                                FunctionCut::NoCut => {}
                                FunctionCut::Logarithm | FunctionCut::Root => {
                                    if !real_path
                                        && scope.query(u, Property::Positive, context)?
                                            != (Truth::True, Evidence::Proved)
                                    {
                                        return Ok(false);
                                    }
                                }
                                FunctionCut::RootFromDegreeTwo => {
                                    let has_cut =
                                        !matches!(degree, Some(LiteralPositiveDegree::One));
                                    if has_cut
                                        && !real_path
                                        && scope.query(u, Property::Positive, context)?
                                            != (Truth::True, Evidence::Proved)
                                    {
                                        return Ok(false);
                                    }
                                }
                            },
                        }
                        stack.push(u);
                    }
                    Some(CallClass::Formal) => return Ok(false),
                    None => return Err(domain::internal("call term without call class")),
                }
            }
            TermKind::Condition => {
                return Err(domain::internal(
                    "condition term reached is_locally_continuous",
                ));
            }
        }
    }

    Ok(true)
}

// ---------------------------------------------------------------------------
// Iterative domain interior over condition AST

/// One step on the explicit heap stack of [`domain_interior`].
enum InteriorStep {
    Visit {
        cond: Term,
        negated: bool,
        known: Option<usize>,
    },
    FinishAnd {
        count: usize,
    },
    FinishOr {
        branches: Vec<Term>,
        known: Option<usize>,
    },
}

/// Iteratively computes the interior condition of `cond` with respect to
/// `variable` under `scope`, using an explicit heap stack.
///
/// Where `cond` is true, the result is true or false: an operand of an `or` that can
/// have no truth value beside a true one is written as [`decided`] does.
pub(super) fn domain_interior(
    cond: &Term,
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    let mut steps = vec![InteriorStep::Visit {
        cond: cond.clone(),
        negated: false,
        known: None,
    }];
    let mut vals: Vec<Term> = Vec::new();
    let mut memo = ValueMemo::default();
    let mut levels = Levels::default();

    while let Some(step) = steps.pop() {
        context.charge(DIFF_CHARGE)?;
        match step {
            InteriorStep::Visit {
                cond,
                negated,
                known,
            } => {
                let Some((shape, children)) = cond.as_condition() else {
                    return Err(domain::internal("non-condition term in domain_interior"));
                };
                if let CondShape::Truth(b) = shape {
                    let effective = if negated { !*b } else { *b };
                    vals.push(Term::truth(effective, context)?);
                    continue;
                }
                if !cond_depends(&cond, variable, context)? {
                    vals.push(Term::truth(true, context)?);
                    continue;
                }
                match shape {
                    CondShape::Truth(_) => {
                        return Err(domain::internal("unreachable truth in domain_interior"));
                    }
                    CondShape::Not => {
                        let Some(inner) = children.first() else {
                            return Err(domain::internal("not condition without child"));
                        };
                        steps.push(InteriorStep::Visit {
                            cond: inner.clone(),
                            negated: !negated,
                            known,
                        });
                    }
                    CondShape::And | CondShape::Or => {
                        let effective_is_and = matches!(shape, CondShape::And) ^ negated;
                        let mut inner = known;
                        if effective_is_and {
                            steps.push(InteriorStep::FinishAnd {
                                count: children.len(),
                            });
                            inner = levels.add(&cond, negated, known);
                        } else {
                            let mut branches = Vec::with_capacity(children.len());
                            for child in children {
                                if negated {
                                    branches.push(Term::not(child, context)?);
                                } else {
                                    branches.push(child.clone());
                                }
                            }
                            steps.push(InteriorStep::FinishOr { branches, known });
                        }
                        for child in children.iter().rev() {
                            steps.push(InteriorStep::Visit {
                                cond: child.clone(),
                                negated,
                                known: inner,
                            });
                        }
                    }
                    CondShape::Comparison(relation) => {
                        if children.len() != 2 {
                            return Err(domain::internal(
                                "comparison condition does not have 2 operands",
                            ));
                        }
                        let lhs = &children[0];
                        let rhs = &children[1];
                        let res = comparison_interior(
                            *relation, negated, lhs, rhs, variable, var_term, scope, context,
                        )?;
                        vals.push(res);
                    }
                    CondShape::Predicate(property) => {
                        if children.len() != 1 {
                            return Err(domain::internal(
                                "predicate condition does not have 1 operand",
                            ));
                        }
                        let res = if negated {
                            Term::truth(false, context)?
                        } else {
                            predicate_interior(
                                &cond,
                                property,
                                &children[0],
                                variable,
                                var_term,
                                scope,
                                context,
                            )?
                        };
                        vals.push(res);
                    }
                    CondShape::Defined => {
                        vals.push(Term::truth(false, context)?);
                    }
                }
            }
            InteriorStep::FinishAnd { count } => {
                if vals.len() < count {
                    return Err(domain::internal("domain_interior stack underflow in and"));
                }
                let start = vals.len() - count;
                let parts: Vec<Term> = vals.drain(start..).collect();
                vals.push(domain::conjoin(&parts, context)?);
            }
            InteriorStep::FinishOr {
                branches,
                known: outer,
            } => {
                let count = branches.len();
                if vals.len() < count {
                    return Err(domain::internal("domain_interior stack underflow in or"));
                }
                let start = vals.len() - count;
                let interiors: Vec<Term> = vals.drain(start..).collect();
                let mut known = Vec::with_capacity(count);
                for (branch, interior) in branches.iter().zip(&interiors) {
                    known.push(match domain::is_truth(interior) {
                        Some(true) => None,
                        _ => Some(operands(branch, true, context)?),
                    });
                }
                let given = given_by_each(&known, context)?;
                let mut disjuncts = Vec::with_capacity(count);
                for (index, interior) in interiors.iter().enumerate() {
                    context.charge(DIFF_CHARGE)?;
                    let mut branch = branches[index].clone();
                    if domain::is_truth(interior) != Some(false)
                        && can_be_undecided(
                            index,
                            &branches,
                            &known,
                            &given,
                            (&mut levels, outer),
                            scope,
                            context,
                        )?
                    {
                        branch = decided(&branch, (&mut levels, outer), &mut memo, scope, context)?;
                        if refutes(&branch, &branch, context)? {
                            continue; // It is true nowhere.
                        }
                    }
                    disjuncts.push(Term::and(&[branch, interior.clone()], context)?);
                }
                vals.push(Term::or(&disjuncts, context)?);
            }
        }
    }

    if vals.len() != 1 {
        return Err(domain::internal(
            "domain_interior did not produce a single root condition",
        ));
    }
    vals.pop()
        .ok_or_else(|| domain::internal("missing root result in domain_interior"))
}

/// Whether the branch at `index` can have no truth value where another one is true and
/// has another interior than `true`, which are the ones with `known` operands.
///
/// It cannot where its operands have the values that they need everywhere, or where the
/// other one, being true, gives them: an operand of an order comparison has to be one of
/// an order comparison there, too, since it has to be real. It cannot either where one
/// of the two refutes the other. The operands that each of the others gives are `given`.
fn can_be_undecided(
    index: usize,
    branches: &[Term],
    known: &[Option<Vec<Operand>>],
    given: &[Operand],
    (levels, outer): (&mut Levels, Option<usize>),
    scope: &Assumptions,
    context: &mut Context,
) -> Result<bool> {
    let branch = &branches[index];
    let mut needed = Vec::new();
    for operand in operands(branch, false, context)? {
        let total = refine::is_domain_total_untracked(&operand.0, context)?
            && (!operand.1 || is_proved_real(&operand.0, scope, context)?);
        if !total
            && !holds_operands(given, std::slice::from_ref(&operand), context)?
            && !levels.has_value(outer, &operand.0, operand.1, context)?
        {
            needed.push(operand);
        }
    }
    if needed.is_empty() {
        return Ok(false);
    }
    for (at, (other, known)) in branches.iter().zip(known).enumerate() {
        context.charge(DIFF_CHARGE)?;
        let Some(known) = known.as_ref().filter(|_| at != index) else {
            continue;
        };
        if !refutes(other, branch, context)?
            && !refutes(branch, other, context)?
            && !holds_operands(known, &needed, context)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// An operand of a comparison or a predicate, and whether it has to be real.
type Operand = (Term, bool);

/// The operands of the comparisons and predicates of `cond`, but for rational numbers;
/// with `when_true`, only of those that have a truth value wherever `cond` is true.
fn operands(cond: &Term, when_true: bool, context: &mut Context) -> Result<Vec<Operand>> {
    let mut steps = vec![(cond.clone(), false)];
    let mut found = Vec::new();
    while let Some((cond, negated)) = steps.pop() {
        context.charge(DIFF_CHARGE)?;
        match cond.as_condition() {
            Some((CondShape::Not, [inner])) => steps.push((inner.clone(), !negated)),
            Some((shape @ (CondShape::And | CondShape::Or), children)) => {
                if !when_true || matches!(shape, CondShape::And) ^ negated {
                    steps.extend(children.iter().map(|child| (child.clone(), negated)));
                }
            }
            _ => {
                if let Some((operands, real)) = operands_with_a_value(&cond) {
                    let terms = operands.iter().filter(|term| term.as_number().is_none());
                    found.extend(terms.map(|term| (term.clone(), real)));
                }
            }
        }
    }
    Ok(found)
}

/// The operands of the shortest of `known` that each of the others holds, too, so that
/// the work does not grow with the square of the number of branches where all of them give
/// the same operand; none for a few of them, where comparing each two is less work.
fn given_by_each(known: &[Option<Vec<Operand>>], context: &mut Context) -> Result<Vec<Operand>> {
    if known.iter().flatten().count() < 5 {
        return Ok(Vec::new());
    }
    let shortest = known.iter().flatten().min_by_key(|operands| operands.len());
    let mut given = shortest.cloned().unwrap_or_default();
    for other in known.iter().flatten() {
        let mut held = Vec::new();
        for operand in given {
            if holds_operands(other, std::slice::from_ref(&operand), context)? {
                held.push(operand);
            }
        }
        given = held;
    }
    Ok(given)
}

/// Whether each operand of `needed` is one of `known`, and a real one where it has to be.
fn holds_operands(known: &[Operand], needed: &[Operand], context: &mut Context) -> Result<bool> {
    for (operand, real) in needed {
        let mut held = false;
        for (other, other_real) in known {
            context.charge(DIFF_CHARGE)?;
            if (*other_real || !real) && other.equals(operand, context)? {
                held = true;
                break;
            }
        }
        if !held {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_proved_real(term: &Term, scope: &Assumptions, context: &mut Context) -> Result<bool> {
    Ok(scope.query(term, Property::Real, context)? == (Truth::True, Evidence::Proved))
}

/// The operands of the comparison or the predicate `atom`, which need a value for it to
/// have a truth value, and whether they also have to be real.
fn operands_with_a_value(atom: &Term) -> Option<(&[Term], bool)> {
    match atom.as_condition() {
        Some((CondShape::Comparison(relation), operands)) => {
            Some((operands, !matches!(relation, Relation::Eq | Relation::Ne)))
        }
        Some((CondShape::Predicate(_), operands)) => Some((operands, false)),
        _ => None,
    }
}

/// The operands of an `and`, or `cond` itself: sorted, as every connective holds them.
fn conjuncts(cond: &Term) -> &[Term] {
    match cond.as_condition() {
        Some((CondShape::And, parts)) => parts,
        _ => std::slice::from_ref(cond),
    }
}

/// Whether the sorted `terms` hold `part`.
fn holds(terms: &[Term], part: &Term, context: &mut Context) -> Result<bool> {
    Ok(find(terms, |term| term, part, context)?.is_ok())
}

/// The place of `term` among the `items` sorted by `key`, or the one where it belongs.
fn find<T>(
    items: &[T],
    key: fn(&T) -> &Term,
    term: &Term,
    context: &mut Context,
) -> Result<std::result::Result<usize, usize>> {
    let (mut low, mut high) = (0, items.len());
    while low < high {
        context.charge(DIFF_CHARGE)?;
        let middle = low + (high - low) / 2;
        match key(&items[middle]).compare(term, context)? {
            Ordering::Equal => return Ok(Ok(middle)),
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
        }
    }
    Ok(Err(low))
}

/// Whether `cond` is false wherever `other` is true, or the reverse, since a conjunct
/// `not(c)` of `cond` negates `other` or a part of it: `c`, or every operand of the
/// `and` `c`, is a conjunct of `other`, or `other` or a conjunct of it is an operand of
/// the `or` `c`.
fn refutes(cond: &Term, other: &Term, context: &mut Context) -> Result<bool> {
    let parts = conjuncts(other);
    for conjunct in conjuncts(cond) {
        context.charge(DIFF_CHARGE)?;
        let Some((CondShape::Not, [inner])) = conjunct.as_condition() else {
            continue;
        };
        let whole = std::slice::from_ref(inner);
        let (every, any): (&[Term], &[Term]) = match inner.as_condition() {
            Some((CondShape::And, operands)) => (operands, &[]),
            Some((CondShape::Or, operands)) => (whole, operands),
            _ => (whole, &[]),
        };
        let mut negated = true;
        for part in every {
            negated = negated && holds(parts, part, context)?;
        }
        if !any.is_empty() {
            for part in std::iter::once(other).chain(parts) {
                negated = negated || holds(any, part, context)?;
            }
        }
        if negated {
            return Ok(true);
        }
    }
    Ok(false)
}

/// One step on the explicit heap stack of [`decided`].
enum DecidedStep {
    /// `in_or`: the condition is a part of an `or`, so that it can be false where the
    /// whole is true.
    Visit {
        cond: Term,
        negated: bool,
        in_or: bool,
    },
    Finish {
        is_and: bool,
        count: usize,
    },
}

/// A condition that is true where `cond` is and false elsewhere, also where `cond` has
/// no truth value: each comparison and each predicate is joined with the condition that
/// it has a truth value. A part of an `or` is not where the parts of `cond` that have to
/// be true share its operands: where one of these has no value, the whole is false.
fn decided(
    cond: &Term,
    (levels, outer): (&mut Levels, Option<usize>),
    memo: &mut ValueMemo,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    let known = operands(cond, true, context)?;
    let mut steps = vec![DecidedStep::Visit {
        cond: cond.clone(),
        negated: false,
        in_or: false,
    }];
    let mut vals: Vec<Term> = Vec::new();
    let mut joined = false;
    while let Some(step) = steps.pop() {
        context.charge(DIFF_CHARGE)?;
        match step {
            DecidedStep::Visit {
                cond,
                negated,
                in_or,
            } => match cond.as_condition() {
                Some((CondShape::Not, [inner])) => steps.push(DecidedStep::Visit {
                    cond: inner.clone(),
                    negated: !negated,
                    in_or,
                }),
                Some((shape @ (CondShape::And | CondShape::Or), children)) => {
                    let is_and = matches!(shape, CondShape::And) ^ negated;
                    steps.push(DecidedStep::Finish {
                        is_and,
                        count: children.len(),
                    });
                    for child in children.iter().rev() {
                        steps.push(DecidedStep::Visit {
                            cond: child.clone(),
                            negated,
                            in_or: in_or || !is_and,
                        });
                    }
                }
                _ => {
                    let mut parts = Vec::new();
                    if !in_or
                        || !holds_operands(&known, &operands(&cond, false, context)?, context)?
                    {
                        parts =
                            truth_conditions(&cond, (&mut *levels, outer), memo, scope, context)?;
                    }
                    joined |= !parts.is_empty();
                    parts.push(if negated {
                        Term::not(&cond, context)?
                    } else {
                        cond
                    });
                    vals.push(domain::conjoin(&parts, context)?);
                }
            },
            DecidedStep::Finish { is_and, count } => {
                if vals.len() < count {
                    return Err(domain::internal("stack underflow in decided"));
                }
                let parts: Vec<Term> = vals.drain(vals.len() - count..).collect();
                vals.push(if is_and {
                    Term::and(&parts, context)?
                } else {
                    Term::or(&parts, context)?
                });
            }
        }
    }
    match vals.pop() {
        Some(whole) if joined => Ok(whole),
        _ => Ok(cond.clone()),
    }
}

/// `cond`, joined with the conditions that `atom` has a truth value: false where it has
/// none.
fn with_truth_conditions(
    cond: Term,
    atom: &Term,
    known: (&mut Levels, Option<usize>),
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    let mut parts = truth_conditions(atom, known, &mut ValueMemo::default(), scope, context)?;
    parts.push(cond);
    domain::conjoin(&parts, context)
}

/// Where the comparison or the predicate `atom` has a truth value: the conjuncts of
/// that condition under `scope`, none where it always has one.
///
/// An operand that holds a `piecewise`, a `substitute` or a `derivative` counts as
/// `defined(...)`, since the domain of nested ones can be exponentially longer than
/// they are. An order comparison also needs real operands.
fn truth_conditions(
    atom: &Term,
    (levels, known): (&mut Levels, Option<usize>),
    memo: &mut ValueMemo,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Vec<Term>> {
    let Some((operands, ordered)) = operands_with_a_value(atom) else {
        return Ok(Vec::new());
    };
    let mut unknown = Vec::new();
    for operand in operands {
        context.charge(DIFF_CHARGE)?;
        if operand.as_number().is_some() || levels.has_value(known, operand, ordered, context)? {
            continue;
        }
        for part in value_conditions(operand, ordered, memo, scope, context)? {
            if !levels.implies(known, part, false, context)? {
                unknown.push(part.clone());
            }
        }
    }
    Ok(unknown)
}

/// The conjuncts of the condition that an operand has a value, by the sorted operands,
/// and those of the condition that it has a real one: the condition of an answer holds
/// the same operands many times.
type ValueMemo = [Vec<(Term, Vec<Term>)>; 2];

fn value_conditions<'a>(
    operand: &Term,
    real: bool,
    memo: &'a mut ValueMemo,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<&'a [Term]> {
    let memo = &mut memo[usize::from(real)];
    let at = match find(memo, |(term, _)| term, operand, context)? {
        Ok(at) => return Ok(&memo[at].1),
        Err(at) => at,
    };
    let mut parts = if super::series::contains_formal(operand, context)? {
        vec![Term::defined(operand, context)?]
    } else {
        refine::erased_term_domain(std::slice::from_ref(operand), context)?
    };
    if real && !is_proved_real(operand, scope, context)? {
        parts.push(Term::property("real", operand, context)?);
    }
    let domain = domain::conjoin(&parts, context)?;
    let domain = refine::simplify_condition_only(&domain, scope, context)?;
    let conditions = match domain::is_truth(&domain) {
        Some(true) => Vec::new(),
        _ => conjuncts(&domain).to_vec(),
    };
    context.charge((memo.len() - at) as u64 / 64)?; // The entries that move.
    memo.insert(at, (operand.clone(), conditions));
    Ok(&memo[at].1)
}

/// What is true around a point wherever a guard is asked for a truth value, since the
/// conditions around it have to be true there: each level names the one around it by its
/// place.
#[derive(Default)]
pub(super) struct Levels(Vec<Known>);

/// Where each of `conds` is true, or false if `negated`, and where all of `outer` is.
struct Known {
    conds: Vec<Term>,
    negated: bool,
    /// Collected when they are asked for first.
    facts: Option<Facts>,
    outer: Option<usize>,
}

/// Sorted: the conditions that are true and those that are false, and the operands that
/// have a value, and a real one, since one of these conditions has a truth value.
#[derive(Default)]
struct Facts {
    trues: Vec<Term>,
    falses: Vec<Term>,
    values: Vec<Term>,
    reals: Vec<Term>,
}

impl Facts {
    /// What follows where each of `conds` is true, or false if `negated`.
    fn of(conds: &[Term], negated: bool, context: &mut Context) -> Result<Facts> {
        let mut facts = Facts::default();
        let mut steps: Vec<_> = conds.iter().map(|cond| (cond.clone(), negated)).collect();
        while let Some((cond, negated)) = steps.pop() {
            context.charge(DIFF_CHARGE)?;
            match cond.as_condition() {
                Some((CondShape::Not, [inner])) => steps.push((inner.clone(), !negated)),
                Some((shape @ (CondShape::And | CondShape::Or), children))
                    if matches!(shape, CondShape::And) ^ negated =>
                {
                    steps.extend(children.iter().map(|child| (child.clone(), negated)));
                }
                _ => {
                    if let Some((operands, real)) = operands_with_a_value(&cond) {
                        let terms = operands.iter().filter(|term| term.as_number().is_none());
                        facts.values.extend(terms.clone().cloned());
                        if real {
                            facts.reals.extend(terms.cloned());
                        }
                    }
                    let truths = match negated {
                        true => &mut facts.falses,
                        false => &mut facts.trues,
                    };
                    truths.push(cond);
                }
            }
        }
        for terms in [
            &mut facts.trues,
            &mut facts.falses,
            &mut facts.values,
            &mut facts.reals,
        ] {
            *terms = witness::sort_and_dedup_terms(terms, context)?;
        }
        Ok(facts)
    }
}

impl Levels {
    /// The place of a new level within `outer`.
    fn add(&mut self, cond: &Term, negated: bool, outer: Option<usize>) -> Option<usize> {
        self.add_all(vec![cond.clone()], negated, outer)
    }

    fn add_all(&mut self, conds: Vec<Term>, negated: bool, outer: Option<usize>) -> Option<usize> {
        self.0.push(Known {
            conds,
            negated,
            facts: None,
            outer,
        });
        Some(self.0.len() - 1)
    }

    /// Whether the conditions of the level can be false.
    fn leaves_a_part(&self, known: Option<usize>) -> bool {
        let conds = known.map_or(&[][..], |known| &self.0[known].conds);
        conds.iter().any(|cond| domain::is_truth(cond).is_none())
    }

    /// Whether `known` or a level around it holds `term` in the list that `list` takes.
    fn holds(
        &mut self,
        known: Option<usize>,
        list: fn(&Facts) -> &[Term],
        term: &Term,
        context: &mut Context,
    ) -> Result<bool> {
        let mut next = known;
        while let Some(known) = next {
            let known = &mut self.0[known];
            let facts = match &mut known.facts {
                Some(facts) => facts,
                none => none.insert(Facts::of(&known.conds, known.negated, context)?),
            };
            if holds(list(facts), term, context)? {
                return Ok(true);
            }
            next = known.outer;
        }
        Ok(false)
    }

    /// Whether the operand has a value, and a real one if it has to be `real`.
    fn has_value(
        &mut self,
        known: Option<usize>,
        operand: &Term,
        real: bool,
        context: &mut Context,
    ) -> Result<bool> {
        let list: fn(&Facts) -> &[Term] = match real {
            true => |facts| &facts.reals,
            false => |facts| &facts.values,
        };
        self.holds(known, list, operand, context)
    }

    /// Whether what is known makes `cond` true, or false if `negated`. Each `and` and
    /// `or` is left at the first operand that decides this.
    fn implies(
        &mut self,
        known: Option<usize>,
        cond: &Term,
        negated: bool,
        context: &mut Context,
    ) -> Result<bool> {
        let mut open: Vec<(Term, bool, usize)> = Vec::new();
        let mut next = (cond.clone(), negated);
        loop {
            context.charge(DIFF_CHARGE)?;
            let (cond, negated) = next;
            let list: fn(&Facts) -> &[Term] = match negated {
                true => |facts| &facts.falses,
                false => |facts| &facts.trues,
            };
            let held = match cond.as_condition() {
                Some((CondShape::Truth(truth), _)) => *truth != negated,
                Some((CondShape::Not, [inner])) => {
                    next = (inner.clone(), !negated);
                    continue;
                }
                _ if self.holds(known, list, &cond, context)? => true,
                Some((CondShape::And | CondShape::Or, [first, ..])) => {
                    next = (first.clone(), negated);
                    open.push((cond, negated, 1));
                    continue;
                }
                _ => false,
            };
            next = loop {
                let Some((cond, negated, count)) = open.last_mut() else {
                    return Ok(held);
                };
                let needs_all = matches!(cond.as_condition(), Some((CondShape::And, _))) ^ *negated;
                match cond.children().get(*count) {
                    Some(child) if held == needs_all => {
                        *count += 1;
                        break (child.clone(), *negated);
                    }
                    _ => {}
                }
                open.pop();
            };
        }
    }
}

/// `guard` without the conjuncts that are true wherever `cond` is, and without each `or`
/// that the other conjuncts of `guard` make true.
fn without_known(guard: Term, cond: &Term, context: &mut Context) -> Result<Term> {
    if domain::is_truth(&guard).is_some() {
        return Ok(guard);
    }
    let mut levels = Levels::default();
    let around = levels.add(cond, false, None);
    let is_or = |part: &&Term| matches!(part.as_condition(), Some((CondShape::Or, _)));
    let parts = conjuncts(&guard);
    let atoms = parts.iter().filter(|part| !is_or(part)).cloned().collect();
    let beside = levels.add_all(atoms, false, around);
    let mut kept = Vec::new();
    for part in parts {
        let known = if is_or(&part) { beside } else { around };
        if !levels.implies(known, part, false, context)? {
            kept.push(part.clone());
        }
    }
    if kept.len() == parts.len() {
        return Ok(guard);
    }
    domain::conjoin(&kept, context)
}

/// Computes the interior of a comparison atom `lhs relation rhs` (or its
/// negation when `negated == true`).
#[allow(
    clippy::too_many_arguments,
    reason = "internal helper passing comparison parts and differentiation scope"
)]
fn comparison_interior(
    relation: Relation,
    negated: bool,
    lhs: &Term,
    rhs: &Term,
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    let order_real_ready = |context: &mut Context| -> Result<bool> {
        let var_real =
            scope.query(var_term, Property::Real, context)? == (Truth::True, Evidence::Proved);
        if !var_real {
            return Ok(false);
        }
        let lhs_real =
            scope.query(lhs, Property::Real, context)? == (Truth::True, Evidence::Proved);
        if !lhs_real {
            return Ok(false);
        }
        let rhs_real =
            scope.query(rhs, Property::Real, context)? == (Truth::True, Evidence::Proved);
        Ok(rhs_real)
    };

    if !negated {
        match relation {
            Relation::Eq => {
                let identical_total =
                    lhs.equals(rhs, context)? && refine::is_domain_total_untracked(lhs, context)?;
                Term::truth(identical_total, context)
            }
            Relation::Ne => {
                let cont = is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                Term::truth(cont, context)
            }
            Relation::Lt | Relation::Gt => {
                let open = order_real_ready(context)?
                    && is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                Term::truth(open, context)
            }
            Relation::Le => {
                let open = order_real_ready(context)?
                    && is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                if open {
                    Term::comparison(Relation::Lt, lhs, rhs, context)
                } else {
                    Term::truth(false, context)
                }
            }
            Relation::Ge => {
                let open = order_real_ready(context)?
                    && is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                if open {
                    Term::comparison(Relation::Gt, lhs, rhs, context)
                } else {
                    Term::truth(false, context)
                }
            }
        }
    } else {
        match relation {
            // not(a == b) -> a != b (open on C wherever continuous)
            Relation::Eq => {
                let cont = is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                Term::truth(cont, context)
            }
            // not(a <= b) -> a > b; not(a >= b) -> a < b (order relations require real path)
            Relation::Le | Relation::Ge => {
                let open = order_real_ready(context)?
                    && is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                Term::truth(open, context)
            }
            // not(a < b) -> a >= b, interior a > b
            Relation::Lt => {
                let open = order_real_ready(context)?
                    && is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                if open {
                    Term::comparison(Relation::Gt, lhs, rhs, context)
                } else {
                    Term::truth(false, context)
                }
            }
            // not(a > b) -> a <= b, interior a < b
            Relation::Gt => {
                let open = order_real_ready(context)?
                    && is_locally_continuous(lhs, variable, var_term, scope, context)?
                    && is_locally_continuous(rhs, variable, var_term, scope, context)?;
                if open {
                    Term::comparison(Relation::Lt, lhs, rhs, context)
                } else {
                    Term::truth(false, context)
                }
            }
            // not(a != b) -> a == b (symmetric with !negated Relation::Eq)
            Relation::Ne => {
                let identical_total =
                    lhs.equals(rhs, context)? && refine::is_domain_total_untracked(lhs, context)?;
                Term::truth(identical_total, context)
            }
        }
    }
}

/// Computes the interior of a positive property predicate `is_<property>(u)`.
fn predicate_interior(
    cond: &Term,
    property: &str,
    u: &Term,
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    let simplified = refine::simplify_condition_only(cond, scope, context)?;
    if let Some(decided) = domain::is_truth(&simplified) {
        return Term::truth(decided, context);
    }
    match property {
        "nonzero" => {
            let cont = is_locally_continuous(u, variable, var_term, scope, context)?;
            Term::truth(cont, context)
        }
        "positive" | "negative" => {
            let real_path = scope.query(var_term, Property::Real, context)?
                == (Truth::True, Evidence::Proved)
                && scope.query(u, Property::Real, context)? == (Truth::True, Evidence::Proved);
            let cont = real_path && is_locally_continuous(u, variable, var_term, scope, context)?;
            Term::truth(cont, context)
        }
        "nonnegative" => {
            let real_path = scope.query(var_term, Property::Real, context)?
                == (Truth::True, Evidence::Proved)
                && scope.query(u, Property::Real, context)? == (Truth::True, Evidence::Proved);
            if real_path && is_locally_continuous(u, variable, var_term, scope, context)? {
                let zero = Term::number(Rational::from(0_i64), context)?;
                Term::comparison(Relation::Gt, u, &zero, context)
            } else {
                Term::truth(false, context)
            }
        }
        "nonpositive" => {
            let real_path = scope.query(var_term, Property::Real, context)?
                == (Truth::True, Evidence::Proved)
                && scope.query(u, Property::Real, context)? == (Truth::True, Evidence::Proved);
            if real_path && is_locally_continuous(u, variable, var_term, scope, context)? {
                let zero = Term::number(Rational::from(0_i64), context)?;
                Term::comparison(Relation::Lt, u, &zero, context)
            } else {
                Term::truth(false, context)
            }
        }
        "real" => {
            let var_real =
                scope.query(var_term, Property::Real, context)? == (Truth::True, Evidence::Proved);
            let u_real =
                scope.query(u, Property::Real, context)? == (Truth::True, Evidence::Proved);
            Term::truth(var_real && u_real, context)
        }
        "zero" | "integer" => Term::truth(false, context),
        _ => Term::truth(false, context),
    }
}

// ---------------------------------------------------------------------------
// Iterative piecewise guard stability (local constancy)

/// One step on the explicit heap stack of [`stability`].
enum StabilityStep {
    /// `joined`: the condition is a part of an `and` or an `or`.
    Visit {
        cond: Term,
        joined: bool,
    },
    FinishConjoin {
        count: usize,
    },
}

/// Iteratively computes a condition guaranteeing that `cond` is locally constant
/// with respect to `variable`, using only legal release-0.2 condition grammar.
///
/// Where `cond` has a truth value, the result is true or false: a part of an `and` or an
/// `or` can have none there, and its stability then is false where it can change with
/// `variable`. It is true for a part without `variable`, which has the same truth value,
/// or none, beside the point, and for `is_complex`, which is never false.
pub(super) fn stability(
    cond: &Term,
    (levels, known): (&mut Levels, Option<usize>),
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Term> {
    let mut steps = vec![StabilityStep::Visit {
        cond: cond.clone(),
        joined: false,
    }];
    let mut vals: Vec<Term> = Vec::new();

    while let Some(step) = steps.pop() {
        context.charge(DIFF_CHARGE)?;
        match step {
            StabilityStep::Visit { cond: node, joined } => {
                let Some((shape, children)) = node.as_condition() else {
                    return Err(domain::internal("non-condition term in stability"));
                };
                if matches!(shape, CondShape::Truth(_)) || !cond_depends(&node, variable, context)?
                {
                    vals.push(Term::truth(true, context)?);
                    continue;
                }
                match shape {
                    CondShape::Truth(_) => {
                        return Err(domain::internal("unreachable truth in stability"));
                    }
                    CondShape::Not => {
                        let Some(inner) = children.first() else {
                            return Err(domain::internal("not condition without child"));
                        };
                        steps.push(StabilityStep::Visit {
                            cond: inner.clone(),
                            joined,
                        });
                    }
                    CondShape::And | CondShape::Or => {
                        steps.push(StabilityStep::FinishConjoin {
                            count: children.len(),
                        });
                        for child in children.iter().rev() {
                            steps.push(StabilityStep::Visit {
                                cond: child.clone(),
                                joined: true,
                            });
                        }
                    }
                    CondShape::Comparison(relation) => {
                        if children.len() != 2 {
                            return Err(domain::internal(
                                "comparison condition does not have 2 operands",
                            ));
                        }
                        let lhs = &children[0];
                        let rhs = &children[1];
                        if matches!(
                            relation,
                            Relation::Lt | Relation::Le | Relation::Gt | Relation::Ge
                        ) {
                            let real_path = scope.query(var_term, Property::Real, context)?
                                == (Truth::True, Evidence::Proved)
                                && scope.query(lhs, Property::Real, context)?
                                    == (Truth::True, Evidence::Proved)
                                && scope.query(rhs, Property::Real, context)?
                                    == (Truth::True, Evidence::Proved);
                            if !real_path {
                                vals.push(Term::truth(false, context)?);
                                continue;
                            }
                        }
                        if lhs.equals(rhs, context)?
                            && refine::is_domain_total_untracked(lhs, context)?
                        {
                            vals.push(Term::truth(true, context)?);
                        } else if is_locally_continuous(lhs, variable, var_term, scope, context)?
                            && is_locally_continuous(rhs, variable, var_term, scope, context)?
                        {
                            let diff = lhs.subtract(rhs, context)?;
                            let zero = Term::number(Rational::from(0_i64), context)?;
                            let stab = Term::comparison(Relation::Ne, &diff, &zero, context)?;
                            let around = (&mut *levels, known);
                            vals.push(if joined {
                                with_truth_conditions(stab, &node, around, scope, context)?
                            } else {
                                stab
                            });
                        } else {
                            vals.push(Term::truth(false, context)?);
                        }
                    }
                    CondShape::Predicate(property) => {
                        if children.len() != 1 {
                            return Err(domain::internal(
                                "predicate condition does not have 1 operand",
                            ));
                        }
                        let u = &children[0];
                        let stab = match property.as_str() {
                            "positive" | "negative" | "nonnegative" | "nonpositive" => {
                                let real_path = scope.query(var_term, Property::Real, context)?
                                    == (Truth::True, Evidence::Proved)
                                    && scope.query(u, Property::Real, context)?
                                        == (Truth::True, Evidence::Proved);
                                if real_path
                                    && is_locally_continuous(u, variable, var_term, scope, context)?
                                {
                                    let zero = Term::number(Rational::from(0_i64), context)?;
                                    Term::comparison(Relation::Ne, u, &zero, context)?
                                } else {
                                    Term::truth(false, context)?
                                }
                            }
                            "nonzero" | "zero" => {
                                if is_locally_continuous(u, variable, var_term, scope, context)? {
                                    let zero = Term::number(Rational::from(0_i64), context)?;
                                    Term::comparison(Relation::Ne, u, &zero, context)?
                                } else {
                                    Term::truth(false, context)?
                                }
                            }
                            "complex" => Term::truth(true, context)?,
                            "integer" | "real" => Term::truth(false, context)?,
                            _ => Term::truth(false, context)?,
                        };
                        let around = (&mut *levels, known);
                        vals.push(if joined && domain::is_truth(&stab).is_none() {
                            with_truth_conditions(stab, &node, around, scope, context)?
                        } else {
                            stab
                        });
                    }
                    CondShape::Defined => {
                        vals.push(Term::truth(false, context)?);
                    }
                }
            }
            StabilityStep::FinishConjoin { count } => {
                if vals.len() < count {
                    return Err(domain::internal("stability stack underflow"));
                }
                let start = vals.len() - count;
                let parts: Vec<Term> = vals.drain(start..).collect();
                vals.push(domain::conjoin(&parts, context)?);
            }
        }
    }

    if vals.len() != 1 {
        return Err(domain::internal(
            "stability did not produce a single root condition",
        ));
    }
    vals.pop()
        .ok_or_else(|| domain::internal("missing root result in stability"))
}

// ---------------------------------------------------------------------------
// Iterative value-term differentiation

/// Result of differentiating one value term node.
struct DiffResult {
    term: Term,
    cond: Term,
}

/// One step on the explicit heap stack of [`diff_term`].
enum DiffStep {
    Visit(Term, Option<usize>),
    FinishSum {
        coeffs: Vec<Rational>,
        cores: Vec<Term>,
    },
    FinishProduct {
        coeff: Rational,
        factors: Vec<Term>,
    },
    FinishPower {
        base: Term,
        exponent: i64,
    },
    FinishRegisteredCall {
        call: Term,
        operand: Term,
        degree: Option<u64>,
        deriv_slot: FunctionDerivative,
        region_slot: FunctionRegion,
        real_path: bool,
        unit_interval_guard: Option<Term>,
    },
    FinishSelectedBranch {
        orig_branch: Term,
    },
    /// The conditions around the `piecewise` give its `guard` the truth value that
    /// selects `orig_branch`.
    FinishKnownBranch {
        known: Option<usize>,
        orig_node: Term,
        guard: Term,
        orig_branch: Term,
    },
    FinishPiecewiseIndependent {
        guard: Term,
        orig_then: Term,
        orig_else: Term,
    },
    FinishPiecewiseDependent {
        known: Option<usize>,
        orig_node: Term,
        guard: Term,
        stab: Term,
        orig_then: Term,
        orig_else: Term,
    },
}

/// Iteratively differentiates `root` with respect to `variable` under `scope`,
/// returning `(derivative_term, derivative_condition)`.
fn diff_term(
    root: &Term,
    (levels, known): (&mut Levels, Option<usize>),
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<DiffResult> {
    let mut steps = vec![DiffStep::Visit(root.clone(), known)];
    let mut results: Vec<DiffResult> = Vec::new();

    while let Some(step) = steps.pop() {
        context.charge(DIFF_CHARGE)?;
        match step {
            DiffStep::Visit(node, known) => {
                visit_diff_node(
                    node,
                    (&mut *levels, known),
                    variable,
                    var_term,
                    scope,
                    &mut steps,
                    &mut results,
                    context,
                )?;
            }
            DiffStep::FinishSum { coeffs, cores } => {
                let items = pop_diff_n(&mut results, coeffs.len())?;
                let res = finish_diff_sum(&coeffs, &cores, items, context)?;
                results.push(res);
            }
            DiffStep::FinishProduct { coeff, factors } => {
                let items = pop_diff_n(&mut results, factors.len())?;
                let res = finish_diff_product(&coeff, &factors, items, context)?;
                results.push(res);
            }
            DiffStep::FinishPower { base, exponent } => {
                let db = pop_diff_one(&mut results)?;
                let res = finish_diff_power(&base, exponent, db, context)?;
                results.push(res);
            }
            DiffStep::FinishRegisteredCall {
                call,
                operand,
                degree,
                deriv_slot,
                region_slot,
                real_path,
                unit_interval_guard,
            } => {
                let du = pop_diff_one(&mut results)?;
                let res = finish_registered_call(
                    &call,
                    &operand,
                    degree,
                    deriv_slot,
                    region_slot,
                    real_path,
                    unit_interval_guard,
                    du,
                    variable,
                    scope,
                    context,
                )?;
                results.push(res);
            }
            DiffStep::FinishSelectedBranch { orig_branch } => {
                let mut res = pop_diff_one(&mut results)?;
                preserve_dropped_bases(&orig_branch, &mut res, context)?;
                results.push(res);
            }
            DiffStep::FinishKnownBranch {
                known,
                orig_node,
                guard,
                orig_branch,
            } => {
                let mut res = pop_diff_one(&mut results)?;
                preserve_dropped_bases(&orig_branch, &mut res, context)?;
                if levels.implies(known, &res.cond, false, context)? {
                    res.cond = Term::truth(true, context)?;
                    results.push(res);
                    continue;
                }
                // The condition of the branch can be too strong where a factor has no
                // derivative: the formal derivative stays where the guard can switch.
                let around = (&mut *levels, known);
                let stab = stability(&guard, around, variable, var_term, scope, context)?;
                let stab = refine::simplify_condition_only(&stab, scope, context)?;
                results.push(match domain::is_truth(&stab) {
                    Some(true) => res,
                    _ => with_formal_fallback(&stab, res, &orig_node, variable, context)?,
                });
            }
            DiffStep::FinishPiecewiseIndependent {
                guard,
                orig_then,
                orig_else,
            } => {
                let mut db = pop_diff_one(&mut results)?;
                let mut da = pop_diff_one(&mut results)?;
                preserve_dropped_bases(&orig_then, &mut da, context)?;
                preserve_dropped_bases(&orig_else, &mut db, context)?;
                let true_c = Term::truth(true, context)?;
                let cond = domain::combine_piecewise_condition(
                    &true_c, &guard, &da.cond, &db.cond, context,
                )?;
                let term = if da.term.equals(&db.term, context)? {
                    da.term
                } else {
                    Term::piecewise(&guard, &da.term, &db.term, context)?
                };
                results.push(DiffResult { term, cond });
            }
            DiffStep::FinishPiecewiseDependent {
                known,
                orig_node,
                guard,
                stab,
                orig_then,
                orig_else,
            } => {
                let mut db = pop_diff_one(&mut results)?;
                let mut da = pop_diff_one(&mut results)?;
                preserve_dropped_bases(&orig_then, &mut da, context)?;
                preserve_dropped_bases(&orig_else, &mut db, context)?;
                let true_c = Term::truth(true, context)?;
                let inner_term = Term::piecewise(&guard, &da.term, &db.term, context)?;
                let mut inner_cond = domain::combine_piecewise_condition(
                    &true_c, &guard, &da.cond, &db.cond, context,
                )?;
                if levels.implies(known, &inner_cond, false, context)? {
                    inner_cond = true_c.clone();
                }
                if domain::is_truth(&stab) == Some(true) {
                    results.push(DiffResult {
                        term: inner_term,
                        cond: inner_cond,
                    });
                } else {
                    let inner = DiffResult {
                        term: inner_term,
                        cond: inner_cond,
                    };
                    results.push(with_formal_fallback(
                        &stab, inner, &orig_node, variable, context,
                    )?);
                }
            }
        }
    }

    if results.len() != 1 {
        return Err(domain::internal(
            "differentiation stack did not produce a single root result",
        ));
    }
    results
        .pop()
        .ok_or_else(|| domain::internal("missing root result on differentiation stack"))
}

/// Dispatches one visited value node in [`diff_term`].
#[allow(
    clippy::too_many_arguments,
    reason = "internal helper passing the traversal state and differentiation scope"
)]
fn visit_diff_node(
    node: Term,
    (levels, known): (&mut Levels, Option<usize>),
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    steps: &mut Vec<DiffStep>,
    results: &mut Vec<DiffResult>,
    context: &mut Context,
) -> Result<()> {
    match node.kind() {
        TermKind::Number | TermKind::Constant => {
            results.push(DiffResult {
                term: Term::number(Rational::from(0_i64), context)?,
                cond: Term::truth(true, context)?,
            });
            return Ok(());
        }
        TermKind::Symbol => {
            let Some(name) = node.as_symbol() else {
                return Err(domain::internal("symbol term without name"));
            };
            let val = if name == variable { 1_i64 } else { 0_i64 };
            results.push(DiffResult {
                term: Term::number(Rational::from(val), context)?,
                cond: Term::truth(true, context)?,
            });
            return Ok(());
        }
        TermKind::Condition => {
            return Err(domain::internal("cannot differentiate a condition term"));
        }
        TermKind::Sum | TermKind::Product | TermKind::Power | TermKind::Call => {}
    }

    if !term_depends(&node, variable, context)? {
        let cond = if node.has_negative_power() && contains_piecewise(&node, context)? {
            erased_negative_base_domain(&node, context)?
        } else {
            Term::truth(true, context)?
        };
        results.push(DiffResult {
            term: Term::number(Rational::from(0_i64), context)?,
            cond,
        });
        return Ok(());
    }

    match node.kind() {
        TermKind::Sum => {
            let Some((_, coeffs, cores)) = node.as_sum() else {
                return Err(domain::internal("sum term without parts"));
            };
            if coeffs.len() != cores.len() {
                return Err(domain::internal(
                    "sum coefficients and cores differ in length",
                ));
            }
            steps.push(DiffStep::FinishSum {
                coeffs: coeffs.to_vec(),
                cores: cores.to_vec(),
            });
            for core in cores.iter().rev() {
                steps.push(DiffStep::Visit(core.clone(), known));
            }
            Ok(())
        }
        TermKind::Product => {
            let Some((coeff, factors)) = node.as_product() else {
                return Err(domain::internal("product term without parts"));
            };
            steps.push(DiffStep::FinishProduct {
                coeff: coeff.clone(),
                factors: factors.to_vec(),
            });
            for factor in factors.iter().rev() {
                steps.push(DiffStep::Visit(factor.clone(), known));
            }
            Ok(())
        }
        TermKind::Power => {
            let Some((base, exp)) = node.as_power() else {
                return Err(domain::internal("power term without parts"));
            };
            if exp == 0 {
                let bases = witness::strict_negative_bases(std::slice::from_ref(base), context)?;
                let conds = domain::nonzero_conditions(&bases, context)?;
                let cond = domain::conjoin(&conds, context)?;
                results.push(DiffResult {
                    term: Term::number(Rational::from(0_i64), context)?,
                    cond,
                });
                return Ok(());
            }
            steps.push(DiffStep::FinishPower {
                base: base.clone(),
                exponent: exp,
            });
            steps.push(DiffStep::Visit(base.clone(), known));
            Ok(())
        }
        TermKind::Call => visit_diff_call(
            node,
            (levels, known),
            variable,
            var_term,
            scope,
            steps,
            results,
            context,
        ),
        TermKind::Number | TermKind::Constant | TermKind::Symbol | TermKind::Condition => {
            Err(domain::internal("unreachable leaf kind in visit_diff_node"))
        }
    }
}

/// Dispatches a `Call` node (`Registered` or `Formal`) in [`diff_term`].
#[allow(
    clippy::too_many_arguments,
    reason = "internal helper passing the traversal state and differentiation scope"
)]
fn visit_diff_call(
    node: Term,
    (levels, known): (&mut Levels, Option<usize>),
    variable: &str,
    var_term: &Term,
    scope: &Assumptions,
    steps: &mut Vec<DiffStep>,
    results: &mut Vec<DiffResult>,
    context: &mut Context,
) -> Result<()> {
    match node.call_class() {
        Some(CallClass::Registered) => {
            let Some(head) = node.as_call() else {
                return Err(domain::internal("registered call without head"));
            };
            let Some(id) = registry::lookup(head.as_bytes()) else {
                return Err(domain::internal(
                    "registered call head missing from registry",
                ));
            };
            let record = registry::record(id);
            let (deriv_slot, region_slot) = read_derivative_slots(id);
            if deriv_slot == FunctionDerivative::Empty {
                return Err(domain::internal(
                    "function registry record has empty derivative slot",
                ));
            }
            if region_slot == FunctionRegion::Empty {
                return Err(domain::internal(
                    "function registry record has empty region slot",
                ));
            }

            let args = node.children();
            let operand = role_arg(&record, args, FunctionRole::Operand)?.clone();
            let degree =
                if let Some(deg_term) = optional_role_arg(&record, args, FunctionRole::Degree)? {
                    if term_depends(deg_term, variable, context)? {
                        let formal = formal_derivative(&node, variable, context)?;
                        let cond = Term::defined(&formal, context)?;
                        results.push(DiffResult { term: formal, cond });
                        return Ok(());
                    }
                    let Some(deg_kind) = classify_literal_positive_degree(deg_term) else {
                        let formal = formal_derivative(&node, variable, context)?;
                        let cond = Term::defined(&formal, context)?;
                        results.push(DiffResult { term: formal, cond });
                        return Ok(());
                    };
                    match deg_kind {
                        LiteralPositiveDegree::One => {
                            steps.push(DiffStep::Visit(operand, known));
                            return Ok(());
                        }
                        LiteralPositiveDegree::Small(deg_u64) => Some(deg_u64),
                        LiteralPositiveDegree::ExceedsU64 => {
                            context.check_width_at(
                                LimitField::Exponent,
                                i64::MAX as u64,
                                None,
                                None,
                            )?;
                            return Err(domain::internal(
                                "degree exceeding u64::MAX bypassed exponent width check",
                            ));
                        }
                    }
                } else {
                    None
                };

            let real_path = scope.query(var_term, Property::Real, context)?
                == (Truth::True, Evidence::Proved)
                && scope.query(&operand, Property::Real, context)?
                    == (Truth::True, Evidence::Proved);

            // Check immediate formal fallbacks before descending into `operand`.
            let mut unit_interval_guard: Option<Term> = None;
            let immediate_formal = match region_slot {
                FunctionRegion::Empty => {
                    return Err(domain::internal(
                        "function registry record has empty region slot",
                    ));
                }
                FunctionRegion::Domain => false,
                FunctionRegion::OffCutOrRealDomain => {
                    !real_path
                        && scope.query(&operand, Property::Positive, context)?
                            != (Truth::True, Evidence::Proved)
                }
                FunctionRegion::OffCutOrRealNonzero => {
                    if real_path {
                        scope.query(&operand, Property::Zero, context)?
                            == (Truth::True, Evidence::Proved)
                    } else {
                        scope.query(&operand, Property::Positive, context)?
                            != (Truth::True, Evidence::Proved)
                    }
                }
                FunctionRegion::RealOpenUnitInterval => {
                    if !real_path {
                        true
                    } else {
                        let minus_one = Term::number(Rational::from(-1_i64), context)?;
                        let one = Term::number(Rational::from(1_i64), context)?;
                        let gt = Term::comparison(Relation::Gt, &operand, &minus_one, context)?;
                        let lt = Term::comparison(Relation::Lt, &operand, &one, context)?;
                        let raw = Term::and(&[gt, lt], context)?;
                        let guard = refine::simplify_condition_only(&raw, scope, context)?;
                        if domain::is_truth(&guard) == Some(false) {
                            true
                        } else {
                            unit_interval_guard = Some(guard);
                            false
                        }
                    }
                }
                FunctionRegion::RealLine => !real_path,
                FunctionRegion::RealNonzero => {
                    if !real_path {
                        true
                    } else {
                        let zero = Term::number(Rational::from(0_i64), context)?;
                        let gt = refine::simplify_condition_only(
                            &Term::comparison(Relation::Gt, &operand, &zero, context)?,
                            scope,
                            context,
                        )?;
                        let lt = refine::simplify_condition_only(
                            &Term::comparison(Relation::Lt, &operand, &zero, context)?,
                            scope,
                            context,
                        )?;
                        domain::is_truth(&gt) == Some(false) && domain::is_truth(&lt) == Some(false)
                    }
                }
            };

            if immediate_formal {
                let formal = formal_derivative(&node, variable, context)?;
                let cond = Term::defined(&formal, context)?;
                results.push(DiffResult { term: formal, cond });
                return Ok(());
            }

            steps.push(DiffStep::FinishRegisteredCall {
                call: node,
                operand: operand.clone(),
                degree,
                deriv_slot,
                region_slot,
                real_path,
                unit_interval_guard,
            });
            steps.push(DiffStep::Visit(operand, known));
            Ok(())
        }
        Some(CallClass::Formal) => {
            if node.as_call() == Some("piecewise") && node.children().len() == 3 {
                let g = &node.children()[0];
                let a = &node.children()[1];
                let b = &node.children()[2];
                let g_simp = refine::simplify_condition_only(g, scope, context)?;
                let truth = if domain::is_truth(&g_simp).is_some() {
                    None
                } else if levels.implies(known, &g_simp, false, context)? {
                    Some(true)
                } else if levels.implies(known, &g_simp, true, context)? {
                    Some(false)
                } else {
                    None
                };
                if let Some(truth) = truth
                    && cond_depends(&g_simp, variable, context)?
                {
                    // Outside this part the value is the formal derivative of the whole term.
                    // Where `g` can switch anywhere, that stands for the part, too: each
                    // further step would repeat both.
                    if steps.is_empty() && levels.leaves_a_part(known) {
                        let around = (&mut *levels, known);
                        let stab = stability(&g_simp, around, variable, var_term, scope, context)?;
                        let stab = refine::simplify_condition_only(&stab, scope, context)?;
                        if domain::is_truth(&stab) == Some(false) {
                            let formal = formal_derivative(&node, variable, context)?;
                            let cond = Term::defined(&formal, context)?;
                            results.push(DiffResult { term: formal, cond });
                            return Ok(());
                        }
                    }
                    let branch = if truth { a } else { b }.clone();
                    steps.push(DiffStep::FinishKnownBranch {
                        known,
                        orig_node: node.clone(),
                        guard: g_simp,
                        orig_branch: branch.clone(),
                    });
                    steps.push(DiffStep::Visit(branch, known));
                    return Ok(());
                }
                match domain::is_truth(&g_simp).or(truth) {
                    Some(true) => {
                        steps.push(DiffStep::FinishSelectedBranch {
                            orig_branch: a.clone(),
                        });
                        steps.push(DiffStep::Visit(a.clone(), known));
                        Ok(())
                    }
                    Some(false) => {
                        steps.push(DiffStep::FinishSelectedBranch {
                            orig_branch: b.clone(),
                        });
                        steps.push(DiffStep::Visit(b.clone(), known));
                        Ok(())
                    }
                    None => {
                        if !cond_depends(&g_simp, variable, context)? {
                            let then = levels.add(&g_simp, false, known);
                            let or_else = levels.add(&g_simp, true, known);
                            steps.push(DiffStep::FinishPiecewiseIndependent {
                                guard: g_simp,
                                orig_then: a.clone(),
                                orig_else: b.clone(),
                            });
                            steps.push(DiffStep::Visit(b.clone(), or_else));
                            steps.push(DiffStep::Visit(a.clone(), then));
                            Ok(())
                        } else {
                            let raw_stab = stability(
                                &g_simp,
                                (&mut *levels, known),
                                variable,
                                var_term,
                                scope,
                                context,
                            )?;
                            let stab = refine::simplify_condition_only(&raw_stab, scope, context)?;
                            if domain::is_truth(&stab) == Some(false) {
                                let formal = formal_derivative(&node, variable, context)?;
                                let cond = Term::defined(&formal, context)?;
                                results.push(DiffResult { term: formal, cond });
                                Ok(())
                            } else {
                                let known = levels.add(&stab, false, known);
                                let then = levels.add(&g_simp, false, known);
                                let or_else = levels.add(&g_simp, true, known);
                                steps.push(DiffStep::FinishPiecewiseDependent {
                                    known,
                                    orig_node: node.clone(),
                                    guard: g_simp,
                                    stab,
                                    orig_then: a.clone(),
                                    orig_else: b.clone(),
                                });
                                steps.push(DiffStep::Visit(b.clone(), or_else));
                                steps.push(DiffStep::Visit(a.clone(), then));
                                Ok(())
                            }
                        }
                    }
                }
            } else {
                let formal = formal_derivative(&node, variable, context)?;
                let cond = Term::defined(&formal, context)?;
                results.push(DiffResult { term: formal, cond });
                Ok(())
            }
        }
        None => Err(domain::internal("call term without call class")),
    }
}

/// `inner` where `stab` is true, and the formal derivative of `node` where it is false.
fn with_formal_fallback(
    stab: &Term,
    inner: DiffResult,
    node: &Term,
    variable: &str,
    context: &mut Context,
) -> Result<DiffResult> {
    let formal = formal_derivative(node, variable, context)?;
    let formal_cond = Term::defined(&formal, context)?;
    if domain::is_truth(stab) == Some(false) {
        return Ok(DiffResult {
            term: formal,
            cond: formal_cond,
        });
    }
    Ok(DiffResult {
        term: Term::piecewise(stab, &inner.term, &formal, context)?,
        cond: domain::combine_piecewise_condition(
            &Term::truth(true, context)?,
            stab,
            &inner.cond,
            &formal_cond,
            context,
        )?,
    })
}

/// Finishes differentiating a `Sum`, conjoining every child derivative
/// condition even for zero coefficients or zero derivatives.
fn finish_diff_sum(
    coeffs: &[Rational],
    cores: &[Term],
    items: Vec<DiffResult>,
    context: &mut Context,
) -> Result<DiffResult> {
    let mut summands = Vec::with_capacity(items.len());
    let mut conds = Vec::with_capacity(items.len());

    for ((coeff, core), dr) in coeffs.iter().zip(cores.iter()).zip(items) {
        context.charge(DIFF_CHARGE)?;
        if domain::is_truth(&dr.cond) != Some(true) {
            conds.push(dr.cond);
        }
        if coeff.is_zero() {
            let bases = witness::strict_negative_bases(std::slice::from_ref(core), context)?;
            conds.extend(domain::nonzero_conditions(&bases, context)?);
        } else if dr.term.as_number().is_some_and(Rational::is_zero) {
            // Derivative summand is identically 0; existence condition already retained.
        } else if *coeff == Rational::from(1_i64) {
            summands.push(dr.term);
        } else {
            let num = Term::number(coeff.clone(), context)?;
            summands.push(Term::product(&[num, dr.term], context)?);
        }
    }

    let term = Term::sum(&summands, context)?;
    let cond = domain::conjoin(&conds, context)?;
    Ok(DiffResult { term, cond })
}

/// Finishes differentiating a `Product` via the product rule, retaining every
/// factor's derivative condition even when `coeff == 0` or a factor derivative
/// is `0`.
fn finish_diff_product(
    coeff: &Rational,
    factors: &[Term],
    items: Vec<DiffResult>,
    context: &mut Context,
) -> Result<DiffResult> {
    let mut conds = Vec::with_capacity(items.len());
    for dr in &items {
        context.charge(DIFF_CHARGE)?;
        if domain::is_truth(&dr.cond) != Some(true) {
            conds.push(dr.cond.clone());
        }
    }

    if coeff.is_zero() {
        let bases = witness::strict_negative_bases(factors, context)?;
        conds.extend(domain::nonzero_conditions(&bases, context)?);
        let term = Term::number(Rational::from(0_i64), context)?;
        let cond = domain::conjoin(&conds, context)?;
        return Ok(DiffResult { term, cond });
    }

    let mut summands = Vec::with_capacity(factors.len());
    for (i, dr) in items.into_iter().enumerate() {
        context.charge(DIFF_CHARGE)?;
        if dr.term.as_number().is_some_and(Rational::is_zero) {
            continue;
        }
        let mut prod_factors = Vec::with_capacity(factors.len());
        prod_factors.push(dr.term);
        for (j, factor) in factors.iter().enumerate() {
            if j != i {
                prod_factors.push(factor.clone());
            }
        }
        summands.push(Term::product(&prod_factors, context)?);
    }

    let raw_sum = Term::sum(&summands, context)?;
    let term = if *coeff == Rational::from(1_i64) {
        raw_sum
    } else {
        let coeff_term = Term::number(coeff.clone(), context)?;
        Term::product(&[coeff_term, raw_sum], context)?
    };
    let cond = domain::conjoin(&conds, context)?;
    Ok(DiffResult { term, cond })
}

/// Finishes differentiating `base^exponent` via the power rule.
fn finish_diff_power(
    base: &Term,
    exponent: i64,
    db: DiffResult,
    context: &mut Context,
) -> Result<DiffResult> {
    let new_exp = match exponent.checked_sub(1) {
        Some(e) => e,
        None => {
            context.check_width_at(LimitField::Exponent, i64::MAX as u64, None, None)?;
            return Err(domain::internal("i64::MIN exponent was admitted"));
        }
    };
    let exp_term = Term::number(Rational::from(exponent), context)?;
    let term = if new_exp == 0 {
        Term::product(&[exp_term, db.term], context)?
    } else {
        let base_pow = base.power(new_exp, context)?;
        Term::product(&[exp_term, base_pow, db.term], context)?
    };
    Ok(DiffResult {
        term,
        cond: db.cond,
    })
}

/// Finishes differentiating a registered call using `deriv_slot` and `region_slot`.
#[allow(
    clippy::too_many_arguments,
    reason = "explicit-stack continuation receiving all precomputed call dispatch fields"
)]
fn finish_registered_call(
    call: &Term,
    operand: &Term,
    degree: Option<u64>,
    deriv_slot: FunctionDerivative,
    region_slot: FunctionRegion,
    real_path: bool,
    unit_interval_guard: Option<Term>,
    du: DiffResult,
    variable: &str,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<DiffResult> {
    if deriv_slot == FunctionDerivative::Sign {
        return finish_sign_derivative(call, operand, du, variable, scope, context);
    }

    let formula = build_derivative_formula(call, operand, degree, deriv_slot, &du.term, context)?;
    match region_slot {
        FunctionRegion::Empty => Err(domain::internal(
            "function registry record has empty region slot",
        )),
        FunctionRegion::Domain | FunctionRegion::OffCutOrRealDomain | FunctionRegion::RealLine => {
            Ok(DiffResult {
                term: formula,
                cond: du.cond,
            })
        }
        FunctionRegion::OffCutOrRealNonzero => {
            if !real_path
                || scope.query(operand, Property::Nonzero, context)?
                    == (Truth::True, Evidence::Proved)
            {
                return Ok(DiffResult {
                    term: formula,
                    cond: du.cond,
                });
            }
            let zero = Term::number(Rational::from(0_i64), context)?;
            let guard = Term::comparison(Relation::Ne, operand, &zero, context)?;
            let formal = formal_derivative(call, variable, context)?;
            let formal_cond = Term::defined(&formal, context)?;
            let true_c = Term::truth(true, context)?;
            let term = Term::piecewise(&guard, &formula, &formal, context)?;
            let cond = domain::combine_piecewise_condition(
                &true_c,
                &guard,
                &du.cond,
                &formal_cond,
                context,
            )?;
            Ok(DiffResult { term, cond })
        }
        FunctionRegion::RealOpenUnitInterval => {
            let guard = match unit_interval_guard {
                Some(g) => g,
                None => {
                    return Err(domain::internal(
                        "missing unit-interval guard in finish_registered_call",
                    ));
                }
            };
            if domain::is_truth(&guard) == Some(true) {
                return Ok(DiffResult {
                    term: formula,
                    cond: du.cond,
                });
            }
            let formal = formal_derivative(call, variable, context)?;
            let formal_cond = Term::defined(&formal, context)?;
            let true_c = Term::truth(true, context)?;
            let term = Term::piecewise(&guard, &formula, &formal, context)?;
            let cond = domain::combine_piecewise_condition(
                &true_c,
                &guard,
                &du.cond,
                &formal_cond,
                context,
            )?;
            Ok(DiffResult { term, cond })
        }
        FunctionRegion::RealNonzero => Ok(DiffResult {
            term: formula,
            cond: du.cond,
        }),
    }
}

/// Evaluates the `FunctionDerivative::Sign` formula on the two real half-lines
/// $u > 0$ and $u < 0$, keeping the derivative formal at $u = 0$.
fn finish_sign_derivative(
    call: &Term,
    u: &Term,
    du: DiffResult,
    variable: &str,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<DiffResult> {
    let zero = Term::number(Rational::from(0_i64), context)?;
    let u_gt_0 = refine::simplify_condition_only(
        &Term::comparison(Relation::Gt, u, &zero, context)?,
        scope,
        context,
    )?;
    let u_lt_0 = refine::simplify_condition_only(
        &Term::comparison(Relation::Lt, u, &zero, context)?,
        scope,
        context,
    )?;

    if domain::is_truth(&u_gt_0) == Some(true) {
        return Ok(du);
    }
    if domain::is_truth(&u_lt_0) == Some(true) {
        let neg_du = du.term.negate(context)?;
        return Ok(DiffResult {
            term: neg_du,
            cond: du.cond,
        });
    }

    let formal = formal_derivative(call, variable, context)?;
    let formal_cond = Term::defined(&formal, context)?;
    if domain::is_truth(&u_gt_0) == Some(false) && domain::is_truth(&u_lt_0) == Some(false) {
        return Ok(DiffResult {
            term: formal,
            cond: formal_cond,
        });
    }

    let true_c = Term::truth(true, context)?;
    let (inner_term, inner_cond) = if domain::is_truth(&u_lt_0) == Some(false) {
        (formal, formal_cond)
    } else {
        let neg_du = du.term.negate(context)?;
        let term = Term::piecewise(&u_lt_0, &neg_du, &formal, context)?;
        let cond =
            domain::combine_piecewise_condition(&true_c, &u_lt_0, &du.cond, &formal_cond, context)?;
        (term, cond)
    };

    if domain::is_truth(&u_gt_0) == Some(false) {
        return Ok(DiffResult {
            term: inner_term,
            cond: inner_cond,
        });
    }

    let outer_term = Term::piecewise(&u_gt_0, &du.term, &inner_term, context)?;
    let outer_cond =
        domain::combine_piecewise_condition(&true_c, &u_gt_0, &du.cond, &inner_cond, context)?;
    Ok(DiffResult {
        term: outer_term,
        cond: outer_cond,
    })
}

/// Instantiates the chain-rule formula for a registered `FunctionDerivative`
/// slot (other than `Sign` and `Empty`).
fn build_derivative_formula(
    call: &Term,
    u: &Term,
    degree: Option<u64>,
    deriv_slot: FunctionDerivative,
    du: &Term,
    context: &mut Context,
) -> Result<Term> {
    match deriv_slot {
        FunctionDerivative::Cosine => {
            let cos_u = call_registered(FunctionId::Cos, std::slice::from_ref(u), context)?;
            Term::product(&[cos_u, du.clone()], context)
        }
        FunctionDerivative::NegativeSine => {
            let sin_u = call_registered(FunctionId::Sin, std::slice::from_ref(u), context)?;
            let minus_one = Term::number(Rational::from(-1_i64), context)?;
            Term::product(&[minus_one, sin_u, du.clone()], context)
        }
        FunctionDerivative::InverseCosineSquared => {
            let cos_u = call_registered(FunctionId::Cos, std::slice::from_ref(u), context)?;
            let sec2 = cos_u.power(-2, context)?;
            Term::product(&[sec2, du.clone()], context)
        }
        FunctionDerivative::Arcsine => {
            let inv_rt = inverse_sqrt_one_minus_sq(u, context)?;
            Term::product(&[inv_rt, du.clone()], context)
        }
        FunctionDerivative::Arccosine => {
            let inv_rt = inverse_sqrt_one_minus_sq(u, context)?;
            let minus_one = Term::number(Rational::from(-1_i64), context)?;
            Term::product(&[minus_one, inv_rt, du.clone()], context)
        }
        FunctionDerivative::Arctangent => {
            let one = Term::number(Rational::from(1_i64), context)?;
            let u2 = u.power(2, context)?;
            let denom = Term::sum(&[one, u2], context)?;
            let inv = denom.power(-1, context)?;
            Term::product(&[inv, du.clone()], context)
        }
        FunctionDerivative::Itself => Term::product(&[call.clone(), du.clone()], context),
        FunctionDerivative::Reciprocal => {
            let inv = u.power(-1, context)?;
            Term::product(&[inv, du.clone()], context)
        }
        FunctionDerivative::RootPower => {
            let n = degree.unwrap_or(2);
            if n < 2 {
                return Err(domain::internal(
                    "root derivative formula reached with degree less than 2",
                ));
            }
            let n_minus_1 = n - 1;
            context.check_width_at(LimitField::Exponent, i64::MAX as u64, Some(n_minus_1), None)?;
            let neg_exp = i64::try_from(n_minus_1)
                .ok()
                .and_then(i64::checked_neg)
                .ok_or_else(|| domain::internal("admitted root exponent did not fit in i64"))?;
            let inv_n = Rational::new(Integer::from(1_i64), Integer::from(n), context)?;
            let inv_n_term = Term::number(inv_n, context)?;
            let root_pow = call.power(neg_exp, context)?;
            Term::product(&[inv_n_term, root_pow, du.clone()], context)
        }
        FunctionDerivative::Sign | FunctionDerivative::Empty => Err(domain::internal(
            "unexpected derivative slot in build_derivative_formula",
        )),
    }
}

/// Builds `sqrt(1 - u^2)^(-1)` using the registry name for `sqrt`.
fn inverse_sqrt_one_minus_sq(u: &Term, context: &mut Context) -> Result<Term> {
    let one = Term::number(Rational::from(1_i64), context)?;
    let u2 = u.power(2, context)?;
    let radicand = one.subtract(&u2, context)?;
    let rt = call_registered(FunctionId::Sqrt, &[radicand], context)?;
    rt.power(-1, context)
}

// ---------------------------------------------------------------------------
// Stack helpers

/// Pops one [`DiffResult`] from `results`.
fn pop_diff_one(results: &mut Vec<DiffResult>) -> Result<DiffResult> {
    results
        .pop()
        .ok_or_else(|| domain::internal("missing operand on differentiation stack"))
}

/// Pops `count` [`DiffResult`]s from `results`, preserving left-to-right order.
fn pop_diff_n(results: &mut Vec<DiffResult>, count: usize) -> Result<Vec<DiffResult>> {
    if results.len() < count {
        return Err(domain::internal("underflow on differentiation stack"));
    }
    let start = results.len() - count;
    Ok(results.drain(start..).collect())
}

// ---------------------------------------------------------------------------
// Test-only 11-slot registry read counters

#[cfg(test)]
pub(crate) fn reset_differentiate_counters() {
    differentiate_counters::reset();
}

#[cfg(test)]
pub(crate) fn differentiate_registry_slot_counts() -> [u64; 11] {
    differentiate_counters::counts()
}

#[cfg(test)]
mod differentiate_counters {
    use std::cell::RefCell;

    use crate::registry::FunctionId;

    thread_local! {
        static SLOTS: RefCell<[u64; 11]> = const { RefCell::new([0; 11]) };
    }

    const fn slot_index(id: FunctionId) -> usize {
        match id {
            FunctionId::Sin => 0,
            FunctionId::Cos => 1,
            FunctionId::Tan => 2,
            FunctionId::Asin => 3,
            FunctionId::Acos => 4,
            FunctionId::Atan => 5,
            FunctionId::Exp => 6,
            FunctionId::Log => 7,
            FunctionId::Sqrt => 8,
            FunctionId::Rootn => 9,
            FunctionId::Abs => 10,
        }
    }

    pub(super) fn record(id: FunctionId) {
        let idx = slot_index(id);
        SLOTS.with(|slots| {
            let mut counts = slots.borrow_mut();
            counts[idx] = counts[idx].saturating_add(1);
        });
    }

    pub(super) fn reset() {
        SLOTS.with(|slots| {
            *slots.borrow_mut() = [0; 11];
        });
    }

    pub(super) fn counts() -> [u64; 11] {
        SLOTS.with(|slots| *slots.borrow())
    }
}
