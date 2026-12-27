//! Iterative negative-exponent witness removal under conditions.
//!
//! Operates strictly through the public accessors and constructors of [`Term`]
//! without native recursion. Every traversal, sorting pass, deduplication, and
//! set difference charges the request [`Context`].

use std::cmp::Ordering;

use crate::number::Rational;
use crate::term::{CallClass, CondShape, Relation, Term, TermKind};
use crate::{Context, Error, FaultKind, LimitField, Result};

use super::FunctionValue;
use super::domain;
use super::refine;

/// One rewriting region (the root term or one branch of a `piecewise`).
struct Region {
    /// Whether a dropped factor is recorded as a whole: the input of the
    /// rewriting holds a scoped call, inside which the bases of negative powers
    /// do not tell where a term is undefined.
    whole: bool,
    /// Bases of negative powers that the rewriting dropped.
    candidates: Vec<Term>,
    /// Terms that the rewriting dropped as a whole.
    dropped: Vec<Term>,
    /// Conditions that the rewriting found on its way.
    extra_conds: Vec<Term>,
}

impl Region {
    fn new(whole: bool) -> Self {
        Self {
            whole,
            candidates: Vec::new(),
            dropped: Vec::new(),
            extra_conds: Vec::new(),
        }
    }

    /// Records what is lost with the dropped `factors`: their strict negative
    /// bases or, in a region that records whole factors, the strict bases of
    /// each negative power, whose nonzero condition also tells where the base is
    /// undefined, and every other factor as a whole.
    fn drop_factors(&mut self, factors: &[Term], context: &mut Context) -> Result<()> {
        if !self.whole {
            self.candidates
                .extend(strict_negative_bases(factors, context)?);
            return Ok(());
        }
        let mut powers = Vec::with_capacity(factors.len());
        for factor in factors {
            if factor.as_power().is_some_and(|(_, exponent)| exponent < 0) {
                powers.push(factor.clone());
            } else {
                context.charge(1)?;
                self.dropped.push(factor.clone());
            }
        }
        self.candidates
            .extend(strict_negative_bases(&powers, context)?);
        Ok(())
    }

    /// Records what is lost with the core of a dropped zero monomial: its
    /// factors, or the core itself when it is not a product.
    fn drop_core(&mut self, core: &Term, context: &mut Context) -> Result<()> {
        match core.as_product() {
            Some((_, factors)) if self.whole => self.drop_factors(factors, context),
            _ => self.drop_factors(std::slice::from_ref(core), context),
        }
    }
}

/// One step on the explicit heap stack of [`remove_negative_exponents`].
enum RewriteStep {
    Visit(Term),
    BeginRegion,
    EndRegion,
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
        name: String,
        arity: usize,
    },
    FinishCondComparison {
        relation: Relation,
        not_count: usize,
    },
    FinishCondPredicate {
        property: String,
        not_count: usize,
    },
    FinishPiecewise,
}

/// A factor item `(base, exponent)` collected during product merging.
struct FactorItem {
    base: Term,
    exponent: i128,
}

/// Collects the sorted, deduplicated non-constant bases `b` of `Power(b, exp)`
/// with `exp < 0` occurring at strict positions of `roots`.
///
/// Descends into power bases, sum cores, product factors, registered call
/// arguments, and `piecewise` conditions only under leading `not` into
/// comparison or property-predicate operands. Never descends into `piecewise`
/// branches or formal `derivative`/`substitute` calls.
pub(crate) fn strict_negative_bases(roots: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    let mut found = Vec::new();
    let mut stack: Vec<Term> = Vec::with_capacity(roots.len());
    for root in roots.iter().rev() {
        stack.push(root.clone());
    }
    while let Some(term) = stack.pop() {
        context.charge(1)?;
        if !term.has_negative_power() {
            continue;
        }
        match term.kind() {
            TermKind::Number | TermKind::Constant | TermKind::Symbol | TermKind::Condition => {}
            TermKind::Power => {
                let Some((base, exp)) = term.as_power() else {
                    return Err(domain::internal("power term without base and exponent"));
                };
                if exp < 0 && base.kind() != TermKind::Constant {
                    found.push(base.clone());
                }
                stack.push(base.clone());
            }
            TermKind::Product => {
                let Some((_, factors)) = term.as_product() else {
                    return Err(domain::internal("product term without factors"));
                };
                for factor in factors.iter().rev() {
                    stack.push(factor.clone());
                }
            }
            TermKind::Sum => {
                let Some((_, _, cores)) = term.as_sum() else {
                    return Err(domain::internal("sum term without cores"));
                };
                for core in cores.iter().rev() {
                    stack.push(core.clone());
                }
            }
            TermKind::Call => {
                if term.call_class() == Some(CallClass::Registered) {
                    for arg in term.children().iter().rev() {
                        stack.push(arg.clone());
                    }
                } else if term.call_class() == Some(CallClass::Formal)
                    && term.as_call() == Some("piecewise")
                    && term.children().len() == 3
                {
                    push_strict_condition_operands(&term.children()[0], &mut stack, context)?;
                }
            }
        }
    }
    sort_and_dedup_terms(&found, context)
}

/// Pushes value operands of an unconditionally strict condition atom onto
/// `stack` (a comparison or property predicate under zero or more `not`s).
fn push_strict_condition_operands(
    cond: &Term,
    stack: &mut Vec<Term>,
    context: &mut Context,
) -> Result<()> {
    let mut current = cond;
    while let Some((CondShape::Not, children)) = current.as_condition() {
        context.charge(1)?;
        let Some(inner) = children.first() else {
            return Err(domain::internal("a `not` condition has no child"));
        };
        current = inner;
    }
    if let Some((CondShape::Comparison(_) | CondShape::Predicate(_), children)) =
        current.as_condition()
    {
        for child in children.iter().rev() {
            stack.push(child.clone());
        }
    }
    Ok(())
}

/// The term and the condition of `value`, with the witnesses of the term in the
/// condition.
///
/// The function values that the library makes hold no witness in the term; one
/// that `FunctionValue::new` makes can, and its condition can leave out what else
/// the term needs.
pub(super) fn separate_witnesses(
    value: &FunctionValue,
    context: &mut Context,
) -> Result<(Term, Term)> {
    if !value.term().has_negative_power() {
        return Ok((value.term().clone(), value.condition().clone()));
    }
    let (term, witnesses) = remove_witnesses(value.term(), value.holds_scoped_call(), context)?;
    let condition = if domain::is_truth(&witnesses) == Some(true) {
        value.condition().clone()
    } else {
        domain::conjoin(&[value.condition().clone(), witnesses], context)?
    };
    Ok((term, condition))
}

/// Removes cancelled negative-exponent witnesses from strict positions of
/// `term`, returning `(rewritten_term, witness_condition)`.
pub(super) fn remove_negative_exponents(
    term: &Term,
    context: &mut Context,
) -> Result<(Term, Term)> {
    remove_witnesses(term, term.holds_scoped_call(), context)
}

/// [`remove_negative_exponents`] for a `term` that is a part of a value.
/// `whole` is whether that value holds a scoped call: the witness that the
/// removal drops can lie inside the call.
pub(super) fn remove_witnesses(
    term: &Term,
    whole: bool,
    context: &mut Context,
) -> Result<(Term, Term)> {
    if term.is_condition() {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "cannot remove negative exponents from a condition",
        ));
    }
    let mut regions = vec![Region::new(whole)];
    let mut steps = vec![RewriteStep::Visit(term.clone())];
    let mut values: Vec<Term> = Vec::new();
    let mut branch_results: Vec<(Term, Term)> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            RewriteStep::Visit(node) => {
                context.charge(1)?;
                visit_term(node, &mut steps, &mut values, context)?;
            }
            RewriteStep::BeginRegion => {
                regions.push(Region::new(whole));
            }
            RewriteStep::EndRegion => {
                let Some(region) = regions.pop() else {
                    return Err(domain::internal("region stack underflow"));
                };
                let Some(region_term) = values.pop() else {
                    return Err(domain::internal("value stack underflow at region end"));
                };
                let finished = finish_region(region, region_term, context)?;
                branch_results.push(finished);
            }
            RewriteStep::FinishPower { exponent } => {
                let Some(base_star) = values.pop() else {
                    return Err(domain::internal("missing power base on rewrite stack"));
                };
                let Some(region) = regions.last_mut() else {
                    return Err(domain::internal("missing active region"));
                };
                let rebuilt = finish_power(base_star, exponent, region, context)?;
                values.push(rebuilt);
            }
            RewriteStep::FinishProduct { coeff, count } => {
                let factors = pop_n(&mut values, count)?;
                let Some(region) = regions.last_mut() else {
                    return Err(domain::internal("missing active region"));
                };
                let rebuilt = finish_product(coeff, factors, region, context)?;
                values.push(rebuilt);
            }
            RewriteStep::FinishSum { constant, coeffs } => {
                let cores = pop_n(&mut values, coeffs.len())?;
                let Some(region) = regions.last_mut() else {
                    return Err(domain::internal("missing active region"));
                };
                let rebuilt = finish_sum(constant, &coeffs, cores, region, context)?;
                values.push(rebuilt);
            }
            RewriteStep::FinishRegisteredCall { name, arity } => {
                let args = pop_n(&mut values, arity)?;
                let rebuilt = Term::call(&name, &args, context)?;
                values.push(rebuilt);
            }
            RewriteStep::FinishCondComparison {
                relation,
                not_count,
            } => {
                let Some(right) = values.pop() else {
                    return Err(domain::internal("missing right comparison operand"));
                };
                let Some(left) = values.pop() else {
                    return Err(domain::internal("missing left comparison operand"));
                };
                let mut cond = Term::comparison(relation, &left, &right, context)?;
                cond = wrap_nots(cond, not_count, context)?;
                values.push(cond);
            }
            RewriteStep::FinishCondPredicate {
                property,
                not_count,
            } => {
                let Some(operand) = values.pop() else {
                    return Err(domain::internal("missing predicate operand"));
                };
                let mut cond = Term::property(&property, &operand, context)?;
                cond = wrap_nots(cond, not_count, context)?;
                values.push(cond);
            }
            RewriteStep::FinishPiecewise => {
                let Some((else_star, c_e_star)) = branch_results.pop() else {
                    return Err(domain::internal("missing else branch result"));
                };
                let Some((then_star, c_a_star)) = branch_results.pop() else {
                    return Err(domain::internal("missing then branch result"));
                };
                let Some(cond_star) = values.pop() else {
                    return Err(domain::internal("missing piecewise condition result"));
                };
                let Some(region) = regions.last_mut() else {
                    return Err(domain::internal("missing enclosing region for piecewise"));
                };
                let rebuilt = finish_piecewise(
                    cond_star, then_star, c_a_star, else_star, c_e_star, region, context,
                )?;
                values.push(rebuilt);
            }
        }
    }

    if regions.len() != 1 || values.len() != 1 || !branch_results.is_empty() {
        return Err(domain::internal(
            "negative-exponent removal ended with unbalanced stacks",
        ));
    }
    let Some(root_region) = regions.pop() else {
        return Err(domain::internal("missing root region"));
    };
    let Some(root_term) = values.pop() else {
        return Err(domain::internal("missing root term"));
    };
    finish_region(root_region, root_term, context)
}

/// Dispatches one visited term onto `steps` or `values`.
fn visit_term(
    node: Term,
    steps: &mut Vec<RewriteStep>,
    values: &mut Vec<Term>,
    context: &mut Context,
) -> Result<()> {
    match node.kind() {
        TermKind::Number | TermKind::Constant | TermKind::Symbol => {
            values.push(node);
            Ok(())
        }
        TermKind::Condition => Err(Error::new(
            FaultKind::Syntax,
            None,
            "cannot remove negative exponents from a condition",
        )),
        TermKind::Power => {
            let Some((base, exponent)) = node.as_power() else {
                return Err(domain::internal("power term without base and exponent"));
            };
            steps.push(RewriteStep::FinishPower { exponent });
            steps.push(RewriteStep::Visit(base.clone()));
            Ok(())
        }
        TermKind::Product => {
            let Some((coeff, factors)) = node.as_product() else {
                return Err(domain::internal(
                    "product term without coefficient and factors",
                ));
            };
            steps.push(RewriteStep::FinishProduct {
                coeff: coeff.clone(),
                count: factors.len(),
            });
            for factor in factors.iter().rev() {
                steps.push(RewriteStep::Visit(factor.clone()));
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
            steps.push(RewriteStep::FinishSum {
                constant: constant.clone(),
                coeffs: coeffs.to_vec(),
            });
            for core in cores.iter().rev() {
                steps.push(RewriteStep::Visit(core.clone()));
            }
            Ok(())
        }
        TermKind::Call => visit_call(node, steps, values, context),
    }
}

/// Dispatches a `Call` node (`Registered` or `Formal`).
fn visit_call(
    node: Term,
    steps: &mut Vec<RewriteStep>,
    values: &mut Vec<Term>,
    context: &mut Context,
) -> Result<()> {
    match node.call_class() {
        Some(CallClass::Registered) => {
            let Some(head) = node.as_call() else {
                return Err(domain::internal("call term without head"));
            };
            let args = node.children();
            steps.push(RewriteStep::FinishRegisteredCall {
                name: String::from(head),
                arity: args.len(),
            });
            for arg in args.iter().rev() {
                steps.push(RewriteStep::Visit(arg.clone()));
            }
            Ok(())
        }
        Some(CallClass::Formal) => {
            if node.as_call() == Some("piecewise") && node.children().len() == 3 {
                let cond = &node.children()[0];
                let then_branch = node.children()[1].clone();
                let else_branch = node.children()[2].clone();
                // Push in reverse execution order:
                // 1. condition rewrite (in current enclosing region)
                // 2. then_branch in fresh region
                // 3. else_branch in fresh region
                // 4. FinishPiecewise
                steps.push(RewriteStep::FinishPiecewise);
                steps.push(RewriteStep::EndRegion);
                steps.push(RewriteStep::Visit(else_branch));
                steps.push(RewriteStep::BeginRegion);
                steps.push(RewriteStep::EndRegion);
                steps.push(RewriteStep::Visit(then_branch));
                steps.push(RewriteStep::BeginRegion);
                schedule_strict_condition_rewrite(cond, steps, values, context)
            } else {
                // Opaque formal calls (`derivative`, `substitute`) remain unchanged.
                values.push(node);
                Ok(())
            }
        }
        _ => Err(domain::internal("call term without call class")),
    }
}

/// Schedules rewriting of unconditionally strict condition atoms (a comparison
/// or property predicate under zero or more leading `not`s) in the enclosing
/// region; leaves `and`, `or`, `defined`, and `truth` untouched.
fn schedule_strict_condition_rewrite(
    cond: &Term,
    steps: &mut Vec<RewriteStep>,
    values: &mut Vec<Term>,
    context: &mut Context,
) -> Result<()> {
    let mut current = cond;
    let mut not_count: usize = 0;
    while let Some((CondShape::Not, children)) = current.as_condition() {
        context.charge(1)?;
        let Some(inner) = children.first() else {
            return Err(domain::internal("a `not` condition has no child"));
        };
        not_count = not_count.saturating_add(1);
        current = inner;
    }
    let Some((shape, children)) = current.as_condition() else {
        return Err(domain::internal("piecewise condition is not a condition"));
    };
    match shape {
        CondShape::Comparison(relation) => {
            if children.len() != 2 {
                return Err(domain::internal(
                    "comparison condition does not have 2 operands",
                ));
            }
            steps.push(RewriteStep::FinishCondComparison {
                relation: *relation,
                not_count,
            });
            steps.push(RewriteStep::Visit(children[1].clone()));
            steps.push(RewriteStep::Visit(children[0].clone()));
            Ok(())
        }
        CondShape::Predicate(property) => {
            if children.len() != 1 {
                return Err(domain::internal(
                    "predicate condition does not have 1 operand",
                ));
            }
            steps.push(RewriteStep::FinishCondPredicate {
                property: property.clone(),
                not_count,
            });
            steps.push(RewriteStep::Visit(children[0].clone()));
            Ok(())
        }
        CondShape::And | CondShape::Or | CondShape::Defined | CondShape::Truth(_) => {
            values.push(cond.clone());
            Ok(())
        }
        _ => Err(domain::internal("unexpected condition shape in piecewise")),
    }
}

/// Wraps `cond` in `not_count` calls to `Term::not`.
fn wrap_nots(mut cond: Term, not_count: usize, context: &mut Context) -> Result<Term> {
    let mut remaining = not_count;
    while remaining > 0 {
        cond = Term::not(&cond, context)?;
        remaining -= 1;
    }
    Ok(cond)
}

/// Rewrites `base_star^exponent`, stripping one witnesses and peeling
/// double-negative powers within `max_exponent`.
fn finish_power(
    base_star: Term,
    exponent: i64,
    region: &mut Region,
    context: &mut Context,
) -> Result<Term> {
    if exponent == 0 {
        region.drop_factors(std::slice::from_ref(&base_star), context)?;
        return Term::number(Rational::from(1_i64), context);
    }
    if exponent < 0
        && let Some((inner, inner_exp)) = base_star.as_power()
        && inner_exp < 0
        && inner.kind() != TermKind::Power
    {
        let prod = i128::from(inner_exp) * i128::from(exponent);
        let max_exp = context.limits().max_exponent.min(i64::MAX as u64);
        if prod <= i128::from(max_exp) {
            let bases = strict_negative_bases(std::slice::from_ref(&base_star), context)?;
            region.candidates.extend(bases);
            return inner.power(prod as i64, context);
        }
    }
    base_star.power(exponent, context)
}

/// Rewrites `coeff * prod(factors)`, stripping zero witnesses and running
/// bounded multi-round opposite-sign factor merging.
fn finish_product(
    coeff: Rational,
    factors: Vec<Term>,
    region: &mut Region,
    context: &mut Context,
) -> Result<Term> {
    if coeff.is_zero() {
        region.drop_factors(&factors, context)?;
        return Term::number(Rational::from(0_i64), context);
    }

    let mut max_depth: u64 = 0;
    for factor in &factors {
        let d = factor.depth();
        if d > max_depth {
            max_depth = d;
        }
    }
    let max_rounds = max_depth.saturating_add(2);

    let mut cur_coeff = coeff;
    let mut cur_factors = factors;
    let mut round: u64 = 0;

    while round < max_rounds {
        context.charge(1)?;
        let (round_coeff, raw_items) =
            collect_product_items(cur_coeff, &cur_factors, region, context)?;

        if round_coeff.is_zero() {
            region.drop_factors(&cur_factors, context)?;
            return Term::number(Rational::from(0_i64), context);
        }

        let merged_factors = merge_product_items(&raw_items, region, context)?;
        let mut all_factors = Vec::with_capacity(merged_factors.len().saturating_add(1));
        if round_coeff != Rational::from(1_i64) {
            all_factors.push(Term::number(round_coeff, context)?);
        }
        all_factors.extend(merged_factors);
        let rebuilt = Term::product(&all_factors, context)?;

        if let Some((rc, rfs)) = rebuilt.as_product() {
            if rc.is_zero() {
                region.drop_factors(rfs, context)?;
                return Term::number(Rational::from(0_i64), context);
            }
            if needs_another_product_round(rfs, context)? {
                cur_coeff = rc.clone();
                cur_factors = rfs.to_vec();
                round += 1;
                continue;
            }
            return Ok(rebuilt);
        }
        if let Some((base, exp)) = rebuilt.as_power()
            && exp == 0
        {
            region.drop_factors(std::slice::from_ref(base), context)?;
            return Term::number(Rational::from(1_i64), context);
        }
        return Ok(rebuilt);
    }

    Err(domain::internal(
        "product negative-exponent removal exceeded round bound",
    ))
}

/// Flattens nested products, strips `Power(_, 0)` witnesses, extracts sum
/// content, and collects `(base, exponent)` items.
fn collect_product_items(
    init_coeff: Rational,
    factors: &[Term],
    region: &mut Region,
    context: &mut Context,
) -> Result<(Rational, Vec<FactorItem>)> {
    let mut coeff = init_coeff;
    let mut items = Vec::new();
    let mut pending: Vec<Term> = Vec::with_capacity(factors.len());
    for factor in factors.iter().rev() {
        pending.push(factor.clone());
    }
    while let Some(factor) = pending.pop() {
        context.charge(1)?;
        match factor.kind() {
            TermKind::Number => {
                let Some(val) = factor.as_number() else {
                    return Err(domain::internal("number term without value"));
                };
                coeff = coeff.multiply(val, context)?;
            }
            TermKind::Product => {
                let Some((pc, pfs)) = factor.as_product() else {
                    return Err(domain::internal("product term without parts"));
                };
                coeff = coeff.multiply(pc, context)?;
                for pf in pfs.iter().rev() {
                    pending.push(pf.clone());
                }
            }
            TermKind::Power => {
                let Some((base, exp)) = factor.as_power() else {
                    return Err(domain::internal("power term without parts"));
                };
                if exp == 0 {
                    region.drop_factors(std::slice::from_ref(base), context)?;
                } else if base.kind() == TermKind::Sum {
                    let (content, prim) = extract_sum_content(base, context)?;
                    if content != Rational::from(1_i64) {
                        let content_pow = content.power(exp, context)?;
                        coeff = coeff.multiply(&content_pow, context)?;
                    }
                    items.push(FactorItem {
                        base: prim,
                        exponent: i128::from(exp),
                    });
                } else {
                    items.push(FactorItem {
                        base: base.clone(),
                        exponent: i128::from(exp),
                    });
                }
            }
            TermKind::Sum => {
                let (content, prim) = extract_sum_content(&factor, context)?;
                if content != Rational::from(1_i64) {
                    coeff = coeff.multiply(&content, context)?;
                }
                items.push(FactorItem {
                    base: prim,
                    exponent: 1,
                });
            }
            TermKind::Constant | TermKind::Symbol | TermKind::Call => {
                items.push(FactorItem {
                    base: factor,
                    exponent: 1,
                });
            }
            TermKind::Condition => {
                return Err(domain::internal("condition inside product"));
            }
        }
    }
    Ok((coeff, items))
}

/// Extracts the canonical content `c` and primitive part `sum / c` of a `Sum`
/// using only public `Term` accessors and constructors.
fn extract_sum_content(sum: &Term, context: &mut Context) -> Result<(Rational, Term)> {
    let Some((constant, coeffs, _)) = sum.as_sum() else {
        return Err(domain::internal("expected sum term for content extraction"));
    };
    let mut content: Option<&Rational> = None;
    for c in coeffs {
        context.charge(1)?;
        if !c.is_zero() {
            content = Some(c);
            break;
        }
    }
    let content = match content {
        Some(c) => c,
        None if !constant.is_zero() => constant,
        None => return Ok((Rational::from(1_i64), sum.clone())),
    };
    if *content == Rational::from(1_i64) {
        return Ok((Rational::from(1_i64), sum.clone()));
    }
    let inv = content.inverse(context)?;
    let inv_term = Term::number(inv, context)?;
    let prim = Term::product(&[inv_term, sum.clone()], context)?;
    Ok((content.clone(), prim))
}

/// Sorts `items` by base with charged `Term::compare`, merges equal bases by
/// summing exponents, records cancelled non-constant negative bases in
/// `region.candidates`, and rebuilds non-zero powers.
fn merge_product_items(
    items: &[FactorItem],
    region: &mut Region,
    context: &mut Context,
) -> Result<Vec<Term>> {
    let order = sort_indices_by(items, |item| &item.base, context)?;
    let mut result = Vec::new();
    let mut pos = 0;
    while pos < order.len() {
        context.charge(1)?;
        let base = &items[order[pos]].base;
        let mut total: i128 = items[order[pos]].exponent;
        let mut had_negative = total < 0;
        let mut next = pos + 1;
        while next < order.len() {
            context.charge(1)?;
            let candidate = &items[order[next]];
            if base.compare(&candidate.base, context)? != Ordering::Equal {
                break;
            }
            if candidate.exponent < 0 {
                had_negative = true;
            }
            total = total
                .checked_add(candidate.exponent)
                .ok_or_else(|| domain::internal("merged exponent overflowed i128"))?;
            next += 1;
        }
        if had_negative && total >= 0 && base.kind() != TermKind::Constant {
            region.candidates.push(base.clone());
            let nested = strict_negative_bases(std::slice::from_ref(base), context)?;
            region.candidates.extend(nested);
        }
        if total != 0 {
            let exp = checked_exponent(total, context)?;
            if exp == 1 {
                result.push(base.clone());
            } else {
                result.push(base.power(exp, context)?);
            }
        }
        pos = next;
    }
    Ok(result)
}

/// Checks `total` against `max_exponent` and `i64::MAX`, returning `i64`.
fn checked_exponent(total: i128, context: &Context) -> Result<i64> {
    let mag_opt = u64::try_from(total.unsigned_abs()).ok();
    context.check_width_at(LimitField::Exponent, i64::MAX as u64, mag_opt, None)?;
    i64::try_from(total).map_err(|_| domain::internal("admitted exponent did not fit in i64"))
}

/// Returns `true` if a canonical product's factor list contains a `Power(_, 0)`
/// witness or adjacent opposite-sign powers of the same base (for instance
/// after root lowering such as `sqrt(x)^2 -> x` next to `x^(-1)`).
fn needs_another_product_round(factors: &[Term], context: &mut Context) -> Result<bool> {
    let mut idx = 0;
    while idx < factors.len() {
        context.charge(1)?;
        if let Some((_, exp)) = factors[idx].as_power()
            && exp == 0
        {
            return Ok(true);
        }
        if idx + 1 < factors.len() {
            let (base_a, exp_a) = factor_base_and_exp(&factors[idx]);
            let (base_b, exp_b) = factor_base_and_exp(&factors[idx + 1]);
            if ((exp_a > 0 && exp_b < 0) || (exp_a < 0 && exp_b > 0))
                && base_a.equals(base_b, context)?
            {
                return Ok(true);
            }
        }
        idx += 1;
    }
    Ok(false)
}

/// Returns `(base, exponent)` of a canonical product factor.
fn factor_base_and_exp(factor: &Term) -> (&Term, i64) {
    match factor.as_power() {
        Some((base, exp)) => (base, exp),
        None => (factor, 1),
    }
}

/// Rewrites a `Sum`, dropping zero-coefficient witness monomials and stripping
/// any newly-formed zero witness produced by `Term::sum`.
fn finish_sum(
    constant: Rational,
    coeffs: &[Rational],
    cores: Vec<Term>,
    region: &mut Region,
    context: &mut Context,
) -> Result<Term> {
    let mut summands = Vec::with_capacity(cores.len().saturating_add(1));
    if !constant.is_zero() {
        summands.push(Term::number(constant, context)?);
    }
    for (coeff, core) in coeffs.iter().zip(cores) {
        context.charge(1)?;
        if coeff.is_zero() {
            region.drop_core(&core, context)?;
        } else if *coeff == Rational::from(1_i64) {
            summands.push(core);
        } else {
            let num = Term::number(coeff.clone(), context)?;
            let scaled = Term::product(&[num, core], context)?;
            summands.push(scaled);
        }
    }
    let combined = Term::sum(&summands, context)?;
    let monomials: usize = summands.iter().map(monomial_count).sum();
    if region.whole && monomial_count(&combined) < monomials {
        drop_cancelled_cores(&summands, &combined, region, context)?;
    }
    strip_sum_zero_witness(combined, region, context)
}

/// The number of monomials of `term` as a summand; a number is none.
fn monomial_count(term: &Term) -> usize {
    match term.as_sum() {
        Some((_, _, cores)) => cores.len(),
        None => usize::from(term.kind() != TermKind::Number),
    }
}

/// Records the cores of `summands` that `combined`, their sum, no longer holds.
/// The rewriting can make two cores equal, as in `log(y + 0/x) - log(y)`; they
/// cancel then, and the witness that the sum keeps names only the poles inside
/// them.
fn drop_cancelled_cores(
    summands: &[Term],
    combined: &Term,
    region: &mut Region,
    context: &mut Context,
) -> Result<()> {
    let mut before = Vec::new();
    for summand in summands {
        push_monomial_cores(summand, &mut before, context)?;
    }
    let mut after = Vec::new();
    push_monomial_cores(combined, &mut after, context)?;
    let before = sort_and_dedup_terms(&before, context)?;
    let after = sort_and_dedup_terms(&after, context)?;
    for core in subtract_sorted_terms(&before, &after, context)? {
        region.drop_core(&core, context)?;
    }
    Ok(())
}

/// Adds the cores of the monomials of `term` as a summand to `cores`.
fn push_monomial_cores(term: &Term, cores: &mut Vec<Term>, context: &mut Context) -> Result<()> {
    if let Some((_, _, own)) = term.as_sum() {
        for core in own {
            context.charge(1)?;
            cores.push(core.clone());
        }
    } else if let Some((_, factors)) = term.as_product() {
        cores.push(Term::product(factors, context)?);
    } else if term.kind() != TermKind::Number {
        context.charge(1)?;
        cores.push(term.clone());
    }
    Ok(())
}

/// Strips any zero product or zero monomial witness from `sum_term`.
fn strip_sum_zero_witness(
    sum_term: Term,
    region: &mut Region,
    context: &mut Context,
) -> Result<Term> {
    if let Some((coeff, factors)) = sum_term.as_product()
        && coeff.is_zero()
    {
        region.drop_factors(factors, context)?;
        return Term::number(Rational::from(0_i64), context);
    }
    if let Some((constant, coeffs, cores)) = sum_term.as_sum() {
        let mut has_zero = false;
        for c in coeffs {
            context.charge(1)?;
            if c.is_zero() {
                has_zero = true;
                break;
            }
        }
        if has_zero {
            let mut clean = Vec::with_capacity(cores.len().saturating_add(1));
            if !constant.is_zero() {
                clean.push(Term::number(constant.clone(), context)?);
            }
            for (coeff, core) in coeffs.iter().zip(cores) {
                context.charge(1)?;
                if coeff.is_zero() {
                    region.drop_core(core, context)?;
                } else if *coeff == Rational::from(1_i64) {
                    clean.push(core.clone());
                } else {
                    let num = Term::number(coeff.clone(), context)?;
                    clean.push(Term::product(&[num, core.clone()], context)?);
                }
            }
            return Term::sum(&clean, context);
        }
    }
    Ok(sum_term)
}

/// Finishes a `piecewise` node after rewriting its condition and both branches
/// in their independent regions.
fn finish_piecewise(
    cond_star: Term,
    then_star: Term,
    c_a_star: Term,
    else_star: Term,
    c_e_star: Term,
    enclosing: &mut Region,
    context: &mut Context,
) -> Result<Term> {
    if then_star.equals(&else_star, context)? {
        let true_cond = Term::truth(true, context)?;
        let g_p = domain::combine_piecewise_condition(
            &true_cond, &cond_star, &c_a_star, &c_e_star, context,
        )?;
        let neg = domain::strict_neg_base_conds(&cond_star, context)?;
        enclosing.extra_conds.extend(neg);
        enclosing.extra_conds.push(g_p);
        return Ok(then_star);
    }
    if domain::is_truth(&c_a_star) != Some(true) || domain::is_truth(&c_e_star) != Some(true) {
        let true_cond = Term::truth(true, context)?;
        let g_p = domain::combine_piecewise_condition(
            &true_cond, &cond_star, &c_a_star, &c_e_star, context,
        )?;
        enclosing.extra_conds.push(g_p);
    }
    Term::piecewise(&cond_star, &then_star, &else_star, context)
}

/// Finishes `region` for `region_term`: emits `b != 0` for each cancelled base
/// in `candidates \ strict_negative_bases(region_term)` and the domain of each
/// term dropped as a whole, and conjoins them with `region.extra_conds`.
fn finish_region(region: Region, region_term: Term, context: &mut Context) -> Result<(Term, Term)> {
    let remaining = strict_negative_bases(std::slice::from_ref(&region_term), context)?;
    let unique_candidates = sort_and_dedup_terms(&region.candidates, context)?;
    let cancelled = subtract_sorted_terms(&unique_candidates, &remaining, context)?;
    let mut conds = domain::nonzero_conditions(&cancelled, context)?;
    let dropped = sort_and_dedup_terms(&region.dropped, context)?;
    conds.extend(refine::erased_term_domain(&dropped, context)?);
    conds.extend(region.extra_conds);
    let cond = domain::conjoin(&conds, context)?;
    Ok((region_term, cond))
}

/// Pops `count` elements from the end of `values` preserving their push order.
fn pop_n(values: &mut Vec<Term>, count: usize) -> Result<Vec<Term>> {
    if values.len() < count {
        return Err(domain::internal("value stack underflow during rewrite"));
    }
    let start = values.len() - count;
    Ok(values.split_off(start))
}

/// Iterative bottom-up merge sort returning sorted indices of `items` ordered
/// by `key(item)` using charged `Term::compare`.
fn sort_indices_by<T, F>(items: &[T], key: F, context: &mut Context) -> Result<Vec<usize>>
where
    F: Fn(&T) -> &Term,
{
    let len = items.len();
    let mut positions: Vec<usize> = (0..len).collect();
    let mut width: usize = 1;
    while width < len {
        let mut merged = Vec::with_capacity(len);
        let mut start = 0;
        while start < len {
            let mid = start.saturating_add(width).min(len);
            let end = mid.saturating_add(width).min(len);
            let mut left = start;
            let mut right = mid;
            while left < mid || right < end {
                context.charge(1)?;
                let take_left = if left >= mid {
                    false
                } else if right >= end {
                    true
                } else {
                    let ord = key(&items[positions[left]])
                        .compare(key(&items[positions[right]]), context)?;
                    ord != Ordering::Greater
                };
                if take_left {
                    merged.push(positions[left]);
                    left += 1;
                } else {
                    merged.push(positions[right]);
                    right += 1;
                }
            }
            start = end;
        }
        positions = merged;
        width = width.saturating_mul(2);
    }
    Ok(positions)
}

/// Sorts and deduplicates `items` using charged `Term::compare`.
pub(super) fn sort_and_dedup_terms(items: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    if items.is_empty() {
        return Ok(Vec::new());
    }
    let order = sort_indices_by(items, |t| t, context)?;
    let mut unique: Vec<Term> = Vec::with_capacity(order.len());
    for idx in order {
        context.charge(1)?;
        let item = &items[idx];
        let is_dup = match unique.last() {
            Some(last) => last.compare(item, context)? == Ordering::Equal,
            None => false,
        };
        if !is_dup {
            unique.push(item.clone());
        }
    }
    Ok(unique)
}

/// Computes `candidates \ remaining` for two sorted, deduplicated term lists,
/// charging every step.
pub(super) fn subtract_sorted_terms(
    candidates: &[Term],
    remaining: &[Term],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let mut result = Vec::new();
    let mut i = 0;
    let mut j = 0;
    while i < candidates.len() {
        context.charge(1)?;
        if j >= remaining.len() {
            result.push(candidates[i].clone());
            i += 1;
        } else {
            match candidates[i].compare(&remaining[j], context)? {
                Ordering::Less => {
                    result.push(candidates[i].clone());
                    i += 1;
                }
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
                Ordering::Greater => {
                    j += 1;
                }
            }
        }
    }
    Ok(result)
}
