//! Iterative, simultaneous single-pass substitution for canonical [`Term`]
//! values and [`FunctionValue`] triples.
//!
//! Traversal runs over explicit heap stacks with zero native recursion,
//! validates all binding names (`FaultKind::InvalidBinding` for empty,
//! malformed, reserved, or duplicate names), converts all replaced-symbol
//! six-class assumption facts into canonical condition predicates via
//! [`Assumptions::mask_basis`], drops replaced symbols from the scope and
//! merges replacement scopes (`FaultKind::ContradictoryAssumptions` on
//! conflict), respects formal `substitute` bound-variable shadowing and
//! capture-free formal `derivative` wrapping, removes newly exposed
//! negative-exponent witnesses, and simplifies only conditions via
//! `refine::simplify_condition_only` (never invoking `FunctionValue::refine`).
//!
//! A part inside `defined` that has no value makes the `defined` false instead
//! of failing, and in the first operand of a `substitute` or a `derivative` one
//! branch of an undecided `piecewise` may be without a value: [`Place`] tells
//! these places apart. Elsewhere one may be only where the condition holds a
//! `piecewise` in such a place ([`holds_kept_condition`]). Where no condition
//! of the result says at which points a condition in the term has a truth
//! value, inside `defined` and in the first operand of a `substitute` or a
//! `derivative`, `refine::simplify_condition_exactly` takes the place of
//! `simplify_condition_only`. The facts about the symbols that such a call
//! binds, or differentiates by, are not used in this operand. The condition of
//! what `FunctionValue::substitute` returns covers the poles of every
//! replacement, whether or not the result still holds it.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::Assumptions;
use crate::context::StorageCost;
use crate::number::Rational;
use crate::registry::{self, FunctionId, FunctionRecord};
use crate::term::{CallClass, CondShape, Relation, Term, TermKind};
use crate::{Context, Error, ErrorKind, FaultKind, LimitScope, Result};

use super::FunctionValue;
use super::domain;
use super::refine;
use super::witness;

/// Work units charged per substitution traversal step.
const SUBS_CHARGE: u64 = 1;

/// Mode of the shared iterative substitution engine.
#[derive(Clone, Copy)]
enum SubstMode {
    /// Pure `Term` substitution: preserves strict `DivisionByZero` on zero
    /// negative powers outside `defined`, simplifies no condition and does not
    /// accumulate call domain conditions.
    TermOnly,
    /// `FunctionValue` substitution: checks registered call domains, maps
    /// negative-power poles outside `defined` to `OutsideDomain`, evaluates
    /// `piecewise` conditions under the scope of the active [`Frame`], and
    /// tracks condition definedness. `exact` is whether the condition of the
    /// value may leave out where a condition in it has no truth value.
    Function { exact: bool },
}

/// One validated replacement entry in an active binding map.
#[derive(Clone)]
struct SubstEntry {
    term: Term,
    condition: Term,
}

/// Active substitution bindings keyed by symbol name.
type BindingMap = BTreeMap<String, SubstEntry>;

/// What holds inside one operand: the active bindings, and the facts that decide
/// its conditions. The facts about a symbol that a formal call around the operand
/// binds, or differentiates by, are not among them.
struct Frame<'s> {
    bindings: BindingMap,
    scope: Cow<'s, Assumptions>,
}

/// Where a part of the input stands. It says what its missing value means and
/// whether the condition of the result says where the part has a value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// The condition of the result holds the domain of the part.
    Outside,
    /// In the first operand of a `substitute` or of a `derivative`. The condition of
    /// the result is `defined` of the call.
    Operand,
    /// In a branch of an undecided `piecewise` in such an operand. A part without a
    /// value does not fail: the point can select the other branch.
    Branch,
    /// In a branch of an undecided `piecewise` outside such an operand. A part
    /// without a value does not fail, and the condition of the result says at which
    /// points the branch is selected.
    OutsideBranch,
    /// Inside `defined`. A part without a value makes the `defined` false.
    Defined,
}

impl Place {
    /// The place of the first operand of a formal call that stands here.
    fn operand(self) -> Self {
        match self {
            Place::Outside => Place::Operand,
            Place::OutsideBranch => Place::Branch,
            place => place,
        }
    }

    /// Whether a part without a value is written as [`no_value`] instead of failing.
    fn allows_no_value(self) -> bool {
        matches!(self, Place::Branch | Place::OutsideBranch | Place::Defined)
    }

    /// Whether the condition of the result holds the domain of the part.
    fn is_outside(self) -> bool {
        matches!(self, Place::Outside | Place::OutsideBranch)
    }
}

/// Bottom-up substitution output for a single node.
///
/// A `condition` that is the literal `false` says that the part has no value at any
/// point. Inside `defined`, `condition` is always a truth literal.
struct SubstResult {
    term: Term,
    condition: Term,
}

/// One step on the explicit heap stack of [`substitute_tree`].
enum SubstStep<'a> {
    Visit {
        node: &'a Term,
        place: Place,
    },
    PopFrame,
    FinishPower {
        exponent: i64,
        place: Place,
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
        record: FunctionRecord,
        name: &'a str,
        arity: usize,
        place: Place,
    },
    PiecewiseAfterCond {
        then_branch: &'a Term,
        else_branch: &'a Term,
        place: Place,
    },
    PiecewiseSelected,
    PiecewiseBoth {
        place: Place,
    },
    FinishDerivative {
        variable: &'a str,
        place: Place,
    },
    FinishSubstitute {
        inner_names: Vec<&'a str>,
        place: Place,
    },
    FinishComparison(Relation),
    FinishPredicate(&'a str),
    FinishDefined,
    FinishNot,
    FinishConnective {
        is_and: bool,
        count: usize,
        place: Place,
    },
}

/// Substitutes `bindings` simultaneously in one pass into the canonical value
/// `term` without re-substituting outputs.
///
/// Every binding name must pass [`crate::term::check_name`] and appear at most
/// once; malformed, empty, reserved (`pi`, `i`, `undefined`), or duplicate
/// binding names fail with `Fault(InvalidBinding)`. Passing a condition as
/// `term` or as any binding value fails with `Fault(Syntax)`.
///
/// Traversal is iterative over explicit heap stacks (zero native recursion).
/// Formal `substitute` nodes shadow their bound variables (and defer outer
/// bindings that would capture a bound name), and formal `derivative` nodes
/// defer bindings targeting or capturing the differentiation variable by
/// wrapping in a formal `substitute` node. On error or cancellation, `term`
/// and `context.retained()` remain unchanged.
///
/// No condition of a `piecewise` is simplified: `0 == 0` stays undecided, and
/// both branches are built then. Inside `defined`, a negative power of 0 or a
/// call outside its domain makes the `defined` false instead of failing. The
/// result has no condition, so it does not say where a binding value has no
/// value: `0*x` with `1/t` for `x` is 0. [`FunctionValue::substitute`] returns
/// these points.
///
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::functions::substitute_term;
/// use kalyx::{Context, Limits, parse};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let expr = parse("x - y", &mut context)?;
/// let bindings = vec![
///     (String::from("x"), parse("y", &mut context)?),
///     (String::from("y"), parse("x", &mut context)?),
/// ];
/// let swapped = substitute_term(&expr, &bindings, &mut context)?;
/// assert_eq!(swapped.display(&mut context)?, "-x + y");
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// - `Fault(Syntax)` when `term` or any binding value is a condition;
/// - `Fault(InvalidBinding)` when any binding name is empty, not a valid
///   identifier, a reserved name (`pi`, `i`, `undefined`), or repeated;
/// - `Fault(DivisionByZero)` and `Fault(OutsideDomain)` from strict term
///   reconstruction outside `defined`, and `Fault(NonIntegerExponent)` from it
///   anywhere;
/// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn substitute_term(
    term: &Term,
    bindings: &[(String, Term)],
    context: &mut Context,
) -> Result<Term> {
    if term.is_condition() {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "the target of `substitute_term` must be a value",
        ));
    }
    substitute_operand(term, bindings, context)
}

/// [`substitute_term`] for an operand of a request, which may also be a
/// condition: the comparisons and connectives of a condition are built again
/// from the replaced operands as the parser builds them.
///
/// # Errors
///
/// As [`substitute_term`], but a condition `term` is not an error.
pub(crate) fn substitute_operand(
    term: &Term,
    bindings: &[(String, Term)],
    context: &mut Context,
) -> Result<Term> {
    let mark = context.mark();
    let result = substitute_operand_inner(term, bindings, context);
    context.restore(mark);
    result
}

fn substitute_operand_inner(
    term: &Term,
    bindings: &[(String, Term)],
    context: &mut Context,
) -> Result<Term> {
    context.charge(SUBS_CHARGE)?;
    let mut map = BTreeMap::new();
    let truth = Term::truth(true, context)?;
    for (name, value) in bindings {
        validate_binding_name(name, &map, context)?;
        if value.is_condition() {
            return Err(Error::new(
                FaultKind::Syntax,
                None,
                "every binding value of `substitute_term` must be a value",
            ));
        }
        map.insert(
            name.clone(),
            SubstEntry {
                term: value.clone(),
                condition: truth.clone(),
            },
        );
    }
    if map.is_empty() {
        context.check_storage(term.storage(), LimitScope::Value)?;
        return Ok(term.clone());
    }
    let scope = Assumptions::new();
    let out = substitute_tree(term, map, SubstMode::TermOnly, &scope, context)?;
    context.check_storage(out.term.storage(), LimitScope::Value)?;
    Ok(out.term)
}

/// Substitutes `bindings` simultaneously into `value`, converting all
/// six-class assumption facts on replaced symbols into canonical conditions,
/// dropping replaced symbols from the scope, merging replacement scopes,
/// removing exposed negative-exponent witnesses, and simplifying conditions
/// without invoking `FunctionValue::refine`. `poles` joins the condition with
/// `b != 0` for the base `b` of every negative power that a replacement writes.
pub(super) fn substitute_function(
    value: &FunctionValue,
    bindings: &[(String, FunctionValue)],
    poles: bool,
    context: &mut Context,
) -> Result<FunctionValue> {
    let mark = context.mark();
    let result = substitute_function_inner(value, bindings, poles, context);
    context.restore(mark);
    result
}

fn substitute_function_inner(
    value: &FunctionValue,
    bindings: &[(String, FunctionValue)],
    poles: bool,
    context: &mut Context,
) -> Result<FunctionValue> {
    context.charge(SUBS_CHARGE)?;
    let mut map = BTreeMap::new();
    let mut removed = BTreeSet::new();
    for (name, fv) in bindings {
        validate_binding_name(name, &map, context)?;
        removed.insert(name.clone());
        map.insert(
            name.clone(),
            SubstEntry {
                term: fv.term().clone(),
                condition: fv.condition().clone(),
            },
        );
    }

    // Build target scope: drop replaced symbols and merge every replacement
    // value's scope in deterministic sorted key order.
    let mut target_scope = value.assumptions().without(&removed, context)?;
    let mut ordered_fvs: BTreeMap<&str, &FunctionValue> = BTreeMap::new();
    for (name, fv) in bindings {
        ordered_fvs.insert(name.as_str(), fv);
    }
    for fv in ordered_fvs.values() {
        target_scope = target_scope.merge(fv.assumptions(), context)?;
    }

    // Convert replaced symbols' facts from `value.assumptions()` into
    // canonical condition predicates, and retain all binding conditions.
    let mut all_conds: Vec<Term> = Vec::new();
    for (&name, &fv) in &ordered_fvs {
        if value.assumptions().contains_symbol(name) {
            let mask = value.assumptions().symbol_mask(name);
            let Some(basis) = Assumptions::mask_basis(mask) else {
                return Err(domain::internal(
                    "assumption scope holds an unrepresentable six-class mask",
                ));
            };
            for &(prop, holds) in basis {
                let pred = Term::property(prop.as_str(), fv.term(), context)?;
                if holds {
                    all_conds.push(pred);
                } else {
                    all_conds.push(Term::not(&pred, context)?);
                }
            }
        }
        if domain::is_truth(fv.condition()) != Some(true) {
            all_conds.push(fv.condition().clone());
        }
    }

    let mode = SubstMode::Function {
        exact: !value.separated,
    };

    // Substitute into the value term and into the accumulated domain condition.
    let sub_term_res = if map.is_empty() {
        SubstResult {
            term: value.term().clone(),
            condition: Term::truth(true, context)?,
        }
    } else {
        substitute_tree(value.term(), map.clone(), mode, &target_scope, context)?
    };
    let sub_cond_res = if map.is_empty() {
        SubstResult {
            term: value.condition().clone(),
            condition: Term::truth(true, context)?,
        }
    } else {
        substitute_tree(value.condition(), map, mode, &target_scope, context)?
    };

    // Remove any newly exposed cancelled negative-exponent witnesses.
    let (clean_term, witness_cond) =
        witness::remove_negative_exponents(&sub_term_res.term, context)?;

    all_conds.push(sub_cond_res.term);
    all_conds.push(sub_cond_res.condition);
    all_conds.push(sub_term_res.condition);
    if domain::is_truth(&witness_cond) != Some(true) {
        all_conds.push(witness_cond);
    }

    let combined_cond = domain::conjoin(&all_conds, context)?;
    let mut simplified_cond =
        refine::simplify_condition_only(&combined_cond, &target_scope, context)?;
    if poles {
        // The result need not hold a replacement, nor show its poles.
        let bound = ordered_fvs.values().map(|fv| fv.term());
        simplified_cond =
            refine::with_simplified_poles(simplified_cond, bound, &target_scope, context)?;
    }

    // Rejects literal `false` with `Fault(OutsideDomain)` and checks combined
    // `LimitScope::Value` storage.
    let mut result = FunctionValue::separated(clean_term, simplified_cond, target_scope, context)?;
    // Without a binding, the term was not walked: a given condition may still not
    // say where a condition in the term has no truth value.
    result.separated = value.separated || !ordered_fvs.is_empty();
    Ok(result)
}

/// Validates a binding name against symbol rules and duplicate keys, mapping
/// any invalid, reserved, or repeated name to `Fault(InvalidBinding)`.
fn validate_binding_name<V>(
    name: &str,
    existing: &BTreeMap<String, V>,
    context: &mut Context,
) -> Result<()> {
    context.charge((name.len() as u64).saturating_add(1))?;
    if crate::term::check_name(name).is_err() {
        let message = if crate::term::is_reserved(name.as_bytes()) {
            "reserved name cannot be bound in a substitution"
        } else {
            "binding name must be a valid identifier"
        };
        return Err(Error::new(FaultKind::InvalidBinding, None, message));
    }
    if existing.contains_key(name) {
        return Err(Error::new(
            FaultKind::InvalidBinding,
            None,
            "duplicate binding for the same variable",
        ));
    }
    Ok(())
}

/// Runs iterative explicit-stack substitution over canonical value or
/// condition tree `root`.
fn substitute_tree<'a>(
    root: &'a Term,
    bindings: BindingMap,
    mode: SubstMode,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<SubstResult> {
    let scope = Cow::Borrowed(scope);
    let mut frames = vec![Frame { bindings, scope }];
    let mut work: Vec<SubstStep<'a>> = vec![SubstStep::Visit {
        node: root,
        place: Place::Outside,
    }];
    let mut results: Vec<SubstResult> = Vec::new();

    while let Some(step) = work.pop() {
        run_step(step, mode, &mut frames, &mut work, &mut results, context)?;
    }

    if results.len() != 1 || frames.len() != 1 {
        return Err(domain::internal(
            "substitution stack ended with unbalanced frames",
        ));
    }
    results
        .pop()
        .ok_or_else(|| domain::internal("missing root result in substitution"))
}

/// Executes one step on the explicit substitution stack.
fn run_step<'a>(
    step: SubstStep<'a>,
    mode: SubstMode,
    frames: &mut Vec<Frame<'_>>,
    work: &mut Vec<SubstStep<'a>>,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    match step {
        SubstStep::Visit { node, place } => {
            context.charge(SUBS_CHARGE)?;
            visit_node(node, place, mode, frames, work, results, context)
        }
        SubstStep::PopFrame => {
            if frames.len() <= 1 {
                return Err(domain::internal("binding stack underflow in substitution"));
            }
            frames.pop();
            Ok(())
        }
        SubstStep::FinishPower { exponent, place } => {
            finish_power(exponent, place, mode, results, context)
        }
        SubstStep::FinishProduct { coeff, count } => {
            finish_product(&coeff, count, results, context)
        }
        SubstStep::FinishSum { constant, coeffs } => {
            finish_sum(&constant, &coeffs, results, context)
        }
        SubstStep::FinishRegisteredCall {
            id,
            record,
            name,
            arity,
            place,
        } => finish_registered_call(id, &record, name, arity, place, mode, results, context),
        SubstStep::PiecewiseAfterCond {
            then_branch,
            else_branch,
            place,
        } => piecewise_after_cond(
            then_branch,
            else_branch,
            place,
            mode,
            frames,
            work,
            results,
            context,
        ),
        SubstStep::PiecewiseSelected => {
            let sel = pop_one(results)?;
            let cond_res = pop_one(results)?;
            let condition = domain::conjoin(&[cond_res.condition, sel.condition], context)?;
            results.push(SubstResult {
                term: sel.term,
                condition,
            });
            Ok(())
        }
        SubstStep::PiecewiseBoth { place } => finish_piecewise_both(place, mode, results, context),
        SubstStep::FinishDerivative { variable, place } => {
            finish_derivative(variable, place, mode, results, context)
        }
        SubstStep::FinishSubstitute { inner_names, place } => {
            finish_substitute(inner_names, place, mode, results, context)
        }
        SubstStep::FinishComparison(relation) => {
            let right = pop_one(results)?;
            let left = pop_one(results)?;
            let term = Term::comparison(relation, &left.term, &right.term, context)?;
            let condition = domain::conjoin(&[left.condition, right.condition], context)?;
            results.push(SubstResult { term, condition });
            Ok(())
        }
        SubstStep::FinishPredicate(prop) => {
            let operand = pop_one(results)?;
            let term = Term::property(prop, &operand.term, context)?;
            results.push(SubstResult {
                term,
                condition: operand.condition,
            });
            Ok(())
        }
        SubstStep::FinishDefined => {
            let operand = pop_one(results)?;
            let truth = Term::truth(true, context)?;
            let term = if domain::is_truth(&operand.condition) == Some(false) {
                Term::truth(false, context)?
            } else {
                Term::defined(&operand.term, context)?
            };
            results.push(SubstResult {
                term,
                condition: truth,
            });
            Ok(())
        }
        SubstStep::FinishNot => {
            let operand = pop_one(results)?;
            let term = Term::not(&operand.term, context)?;
            results.push(SubstResult {
                term,
                condition: operand.condition,
            });
            Ok(())
        }
        SubstStep::FinishConnective {
            is_and,
            count,
            place,
        } => finish_connective(is_and, count, place, results, context),
    }
}

/// Dispatches one visited canonical `Term` node onto `work` or `results`.
#[allow(
    clippy::too_many_arguments,
    reason = "explicit-stack visitor threads stack state and mode without recursion"
)]
fn visit_node<'a>(
    node: &'a Term,
    place: Place,
    mode: SubstMode,
    frames: &mut Vec<Frame<'_>>,
    work: &mut Vec<SubstStep<'a>>,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    match node.kind() {
        TermKind::Number | TermKind::Constant => {
            let condition = Term::truth(true, context)?;
            results.push(SubstResult {
                term: node.clone(),
                condition,
            });
            Ok(())
        }
        TermKind::Symbol => {
            let Some(name) = node.as_symbol() else {
                return Err(domain::internal("symbol term without name"));
            };
            let active = &active_frame(frames)?.bindings;
            if let Some(entry) = active.get(name) {
                let condition = if place == Place::Defined {
                    Term::truth(true, context)?
                } else {
                    entry.condition.clone()
                };
                results.push(SubstResult {
                    term: entry.term.clone(),
                    condition,
                });
            } else {
                let condition = Term::truth(true, context)?;
                results.push(SubstResult {
                    term: node.clone(),
                    condition,
                });
            }
            Ok(())
        }
        TermKind::Power => {
            let Some((base, exponent)) = node.as_power() else {
                return Err(domain::internal("power term without base and exponent"));
            };
            work.push(SubstStep::FinishPower { exponent, place });
            work.push(SubstStep::Visit { node: base, place });
            Ok(())
        }
        TermKind::Product => {
            let Some((coeff, factors)) = node.as_product() else {
                return Err(domain::internal("product term without parts"));
            };
            work.push(SubstStep::FinishProduct {
                coeff: coeff.clone(),
                count: factors.len(),
            });
            for factor in factors.iter().rev() {
                work.push(SubstStep::Visit {
                    node: factor,
                    place,
                });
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
            work.push(SubstStep::FinishSum {
                constant: constant.clone(),
                coeffs: coeffs.to_vec(),
            });
            for core in cores.iter().rev() {
                work.push(SubstStep::Visit { node: core, place });
            }
            Ok(())
        }
        TermKind::Call => visit_call(node, place, mode, frames, work, results, context),
        TermKind::Condition => visit_condition(node, place, work, results, context),
    }
}

/// Dispatches a canonical `Call` node (`Registered` or `Formal`).
#[allow(
    clippy::too_many_arguments,
    reason = "explicit-stack call visitor threads scope and mode without recursion"
)]
fn visit_call<'a>(
    node: &'a Term,
    place: Place,
    mode: SubstMode,
    frames: &mut Vec<Frame<'_>>,
    work: &mut Vec<SubstStep<'a>>,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    match node.call_class() {
        Some(CallClass::Registered) => {
            let Some(name) = node.as_call() else {
                return Err(domain::internal("call term without head name"));
            };
            let id = registry::resolve(name.as_bytes(), None)?;
            let record = registry::record(id);
            let args = node.children();
            work.push(SubstStep::FinishRegisteredCall {
                id,
                record,
                name,
                arity: args.len(),
                place,
            });
            for arg in args.iter().rev() {
                work.push(SubstStep::Visit { node: arg, place });
            }
            Ok(())
        }
        Some(CallClass::Formal) => {
            if node.as_call() == Some("piecewise") && node.children().len() == 3 {
                let children = node.children();
                work.push(SubstStep::PiecewiseAfterCond {
                    then_branch: &children[1],
                    else_branch: &children[2],
                    place,
                });
                work.push(SubstStep::Visit {
                    node: &children[0],
                    place,
                });
                return Ok(());
            }
            if let Some((expr, variable, order)) = node.as_derivative() {
                let active = active_frame(frames)?.bindings.clone();
                let Some(inner_bindings) =
                    classify_derivative_bindings(expr, variable, &active, context)?
                else {
                    return wrap_formal_node(node, &active, place, mode, results, context);
                };
                work.push(SubstStep::FinishDerivative { variable, place });
                // Visit `order` under the outer frame, and `expr` under the
                // safe inner bindings (restored by `PopFrame`).
                work.push(SubstStep::Visit { node: order, place });
                work.push(SubstStep::PopFrame);
                work.push(SubstStep::Visit {
                    node: expr,
                    place: place.operand(),
                });
                push_frame(frames, inner_bindings, &BTreeSet::from([variable]), context)?;
                return Ok(());
            }
            if let Some(target) = node.as_substitute_target()
                && let Some(count) = node.substitute_binding_count()
            {
                let mut inner_names = Vec::with_capacity(count);
                let mut inner_bound_set = BTreeSet::new();
                let mut rhs_terms = Vec::with_capacity(count);
                for idx in 0..count {
                    let Some((name, val)) = node.substitute_binding(idx) else {
                        return Err(domain::internal("missing substitute binding"));
                    };
                    inner_names.push(name);
                    inner_bound_set.insert(name);
                    rhs_terms.push(val);
                }
                let active = active_frame(frames)?.bindings.clone();
                let Some(inner_bindings) =
                    classify_substitute_bindings(target, &inner_bound_set, &active, context)?
                else {
                    return wrap_formal_node(node, &active, place, mode, results, context);
                };
                work.push(SubstStep::FinishSubstitute { inner_names, place });
                // RHS values are evaluated under the outer bindings (after
                // `PopFrame` restores them).
                for val in rhs_terms.into_iter().rev() {
                    work.push(SubstStep::Visit { node: val, place });
                }
                work.push(SubstStep::PopFrame);
                work.push(SubstStep::Visit {
                    node: target,
                    place: place.operand(),
                });
                push_frame(frames, inner_bindings, &inner_bound_set, context)?;
                return Ok(());
            }
            Err(domain::internal("unknown formal call shape"))
        }
        _ => Err(domain::internal("call term without call class")),
    }
}

/// Checks whether active bindings can be pushed inside a formal
/// `derivative(expr, variable, order)` without an outer wrapper:
///
/// - If any binding whose key is free in `expr` targets `variable` or has
///   `variable` free in its replacement, returns `None` so the caller wraps
///   the untouched formal node simultaneously in `Term::substitute`.
/// - Otherwise returns `Some(inner)` containing all active bindings whose key
///   is free in `expr`, safe to push inside with no outer wrapper.
fn classify_derivative_bindings(
    expr: &Term,
    variable: &str,
    active: &BindingMap,
    context: &mut Context,
) -> Result<Option<BindingMap>> {
    if active.is_empty() {
        return Ok(Some(BTreeMap::new()));
    }
    let free_expr: BTreeSet<String> = expr.free_symbols(context)?.into_iter().collect();
    let mut inner = BTreeMap::new();
    for (key, entry) in active {
        context.charge(SUBS_CHARGE)?;
        if !free_expr.contains(key) {
            continue;
        }
        if key == variable {
            return Ok(None);
        }
        let free_rhs: BTreeSet<String> = entry.term.free_symbols(context)?.into_iter().collect();
        if free_rhs.contains(variable) {
            return Ok(None);
        }
        inner.insert(key.clone(), entry.clone());
    }
    Ok(Some(inner))
}

/// Checks whether active bindings can be pushed inside a formal
/// `substitute(target, b1 = v1, ...)` without an outer wrapper:
///
/// - Bindings whose key is in `inner_bound` are shadowed inside `target`.
/// - If any unshadowed binding whose key occurs free in `target` has any
///   `inner_bound` symbol free in its replacement, returns `None` so the
///   caller wraps the untouched formal node simultaneously in
///   `Term::substitute` (preventing capture and sequential re-substitution).
/// - Otherwise returns `Some(inner)` containing all unshadowed active bindings
///   whose key is free in `target`, safe to push inside with no outer wrapper.
fn classify_substitute_bindings(
    target: &Term,
    inner_bound: &BTreeSet<&str>,
    active: &BindingMap,
    context: &mut Context,
) -> Result<Option<BindingMap>> {
    if active.is_empty() {
        return Ok(Some(BTreeMap::new()));
    }
    let free_target: BTreeSet<String> = target.free_symbols(context)?.into_iter().collect();
    let mut inner = BTreeMap::new();
    for (key, entry) in active {
        context.charge(SUBS_CHARGE)?;
        if inner_bound.contains(key.as_str()) || !free_target.contains(key) {
            continue;
        }
        let free_rhs = entry.term.free_symbols(context)?;
        if free_rhs
            .iter()
            .any(|sym| inner_bound.contains(sym.as_str()))
        {
            return Ok(None);
        }
        inner.insert(key.clone(), entry.clone());
    }
    Ok(Some(inner))
}

/// Wraps an untouched formal `derivative` or `substitute` node in an outer
/// simultaneous `Term::substitute(node, relevant)` containing every active
/// binding whose key occurs free in `node`.
fn wrap_formal_node(
    node: &Term,
    active: &BindingMap,
    place: Place,
    mode: SubstMode,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let free_node: BTreeSet<String> = node.free_symbols(context)?.into_iter().collect();
    let mut pairs: Vec<(&str, Term)> = Vec::new();
    let mut cond_parts: Vec<Term> = Vec::new();
    let mut any_false = false;
    for (key, entry) in active {
        context.charge(SUBS_CHARGE)?;
        if !free_node.contains(key) {
            continue;
        }
        pairs.push((key.as_str(), entry.term.clone()));
        if domain::is_truth(&entry.condition) == Some(false) {
            any_false = true;
        }
        cond_parts.push(entry.condition.clone());
    }
    let term = if pairs.is_empty() {
        node.clone()
    } else {
        Term::substitute(node, &pairs, context)?
    };
    let condition = match mode {
        SubstMode::TermOnly => Term::truth(true, context)?,
        SubstMode::Function { .. } => {
            if place == Place::Defined {
                Term::truth(!any_false, context)?
            } else {
                cond_parts.push(Term::defined(&term, context)?);
                domain::conjoin(&cond_parts, context)?
            }
        }
    };
    results.push(SubstResult { term, condition });
    Ok(())
}

/// Dispatches a canonical condition node onto `work` or `results`.
fn visit_condition<'a>(
    node: &'a Term,
    place: Place,
    work: &mut Vec<SubstStep<'a>>,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let Some((shape, children)) = node.as_condition() else {
        return Err(domain::internal("condition term without shape"));
    };
    match shape {
        CondShape::Truth(_) => {
            let condition = Term::truth(true, context)?;
            results.push(SubstResult {
                term: node.clone(),
                condition,
            });
            Ok(())
        }
        CondShape::Comparison(relation) => {
            if children.len() != 2 {
                return Err(domain::internal(
                    "comparison condition does not have 2 children",
                ));
            }
            work.push(SubstStep::FinishComparison(*relation));
            work.push(SubstStep::Visit {
                node: &children[1],
                place,
            });
            work.push(SubstStep::Visit {
                node: &children[0],
                place,
            });
            Ok(())
        }
        CondShape::Predicate(prop) => {
            if children.len() != 1 {
                return Err(domain::internal(
                    "predicate condition does not have 1 child",
                ));
            }
            work.push(SubstStep::FinishPredicate(prop.as_str()));
            work.push(SubstStep::Visit {
                node: &children[0],
                place,
            });
            Ok(())
        }
        CondShape::Defined => {
            if children.len() != 1 {
                return Err(domain::internal("defined condition does not have 1 child"));
            }
            work.push(SubstStep::FinishDefined);
            work.push(SubstStep::Visit {
                node: &children[0],
                place: Place::Defined,
            });
            Ok(())
        }
        CondShape::Not => {
            if children.len() != 1 {
                return Err(domain::internal("not condition does not have 1 child"));
            }
            work.push(SubstStep::FinishNot);
            work.push(SubstStep::Visit {
                node: &children[0],
                place,
            });
            Ok(())
        }
        CondShape::And => {
            work.push(SubstStep::FinishConnective {
                is_and: true,
                count: children.len(),
                place,
            });
            for child in children.iter().rev() {
                work.push(SubstStep::Visit { node: child, place });
            }
            Ok(())
        }
        CondShape::Or => {
            work.push(SubstStep::FinishConnective {
                is_and: false,
                count: children.len(),
                place,
            });
            for child in children.iter().rev() {
                work.push(SubstStep::Visit { node: child, place });
            }
            Ok(())
        }
    }
}

fn finish_power(
    exponent: i64,
    place: Place,
    mode: SubstMode,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let base = pop_one(results)?;
    match base.term.power(exponent, context) {
        Ok(term) => {
            results.push(SubstResult {
                term,
                condition: base.condition,
            });
            Ok(())
        }
        Err(error)
            if exponent < 0
                && matches!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero)) =>
        {
            if place.allows_no_value() {
                results.push(no_value(context)?);
                return Ok(());
            }
            match mode {
                SubstMode::TermOnly => Err(error),
                SubstMode::Function { .. } => Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "substitution evaluates a negative power at zero",
                )),
            }
        }
        Err(error) => Err(error),
    }
}

/// A part that has no value at any point, written `acos(exp(1))^(-1)`: every
/// operation keeps this power, also beside a factor 0, and `approx` finds that
/// `exp(1)` is outside the domain of `acos`. Its condition `false` holds for every
/// part around it, up to a `defined`, which is false then, or to a `piecewise` or
/// a connective that can leave the part out.
fn no_value(context: &mut Context) -> Result<SubstResult> {
    let one = Term::number(Rational::from(1_i64), context)?;
    let argument = Term::call("exp", &[one], context)?;
    let undefined = Term::call("acos", &[argument], context)?;
    Ok(SubstResult {
        term: undefined.power(-1, context)?,
        condition: Term::truth(false, context)?,
    })
}

fn finish_product(
    coeff: &Rational,
    count: usize,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let items = pop_n(results, count)?;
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
    results.push(SubstResult { term, condition });
    Ok(())
}

fn finish_sum(
    constant: &Rational,
    coeffs: &[Rational],
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let items = pop_n(results, coeffs.len())?;
    let mut summands = Vec::with_capacity(coeffs.len().saturating_add(1));
    let mut conds = Vec::with_capacity(coeffs.len());
    if !constant.is_zero() {
        summands.push(Term::number(constant.clone(), context)?);
    }
    for (c, item) in coeffs.iter().zip(items) {
        context.charge(SUBS_CHARGE)?;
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
    results.push(SubstResult { term, condition });
    Ok(())
}

#[allow(
    clippy::too_many_arguments,
    reason = "registered call reconstruction needs id, record, mode, and definedness flag"
)]
fn finish_registered_call(
    id: FunctionId,
    record: &FunctionRecord,
    name: &str,
    arity: usize,
    place: Place,
    mode: SubstMode,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let items = pop_n(results, arity)?;
    let mut args = Vec::with_capacity(arity);
    let mut conds = Vec::with_capacity(arity.saturating_add(1));
    for item in items {
        args.push(item.term);
        conds.push(item.condition);
    }
    let term = match Term::call(name, &args, context) {
        Ok(term) => term,
        Err(error)
            if place.allows_no_value()
                && matches!(
                    error.kind(),
                    ErrorKind::Fault(FaultKind::OutsideDomain | FaultKind::DivisionByZero)
                ) =>
        {
            results.push(no_value(context)?);
            return Ok(());
        }
        Err(error) => return Err(error),
    };
    if matches!(mode, SubstMode::Function { .. }) || place == Place::Defined {
        let call_cond = domain::call_domain(id, record, &args, context)?;
        if domain::is_truth(&call_cond) == Some(false) {
            if place.allows_no_value() {
                // The term can cancel, so it does not say that it has no value.
                results.push(no_value(context)?);
                return Ok(());
            }
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "substituted function call is outside its domain",
            ));
        }
        if place != Place::Defined {
            conds.push(call_cond);
        }
    }
    let condition = domain::conjoin(&conds, context)?;
    results.push(SubstResult { term, condition });
    Ok(())
}

#[allow(
    clippy::too_many_arguments,
    reason = "lazy piecewise dispatcher threads branches, mode, and stack state"
)]
fn piecewise_after_cond<'a>(
    then_branch: &'a Term,
    else_branch: &'a Term,
    place: Place,
    mode: SubstMode,
    frames: &[Frame<'_>],
    work: &mut Vec<SubstStep<'a>>,
    results: &mut [SubstResult],
    context: &mut Context,
) -> Result<()> {
    let Some(cond_res) = results.last_mut() else {
        return Err(domain::internal(
            "missing piecewise condition on substitution stack",
        ));
    };
    if let SubstMode::Function { exact } = mode {
        let [outer, ..] = frames else {
            return Err(domain::internal("empty binding stack in substitution"));
        };
        if exact || !place.is_outside() {
            // No condition of the result says where this one has no truth value.
            let scope = &active_frame(frames)?.scope;
            cond_res.term = refine::simplify_condition_exactly(&cond_res.term, scope, context)?;
        } else {
            cond_res.term = refine::simplify_condition_only(&cond_res.term, &outer.scope, context)?;
        }
    }
    match domain::is_truth(&cond_res.term) {
        Some(true) => {
            work.push(SubstStep::PiecewiseSelected);
            work.push(SubstStep::Visit {
                node: then_branch,
                place,
            });
        }
        Some(false) => {
            work.push(SubstStep::PiecewiseSelected);
            work.push(SubstStep::Visit {
                node: else_branch,
                place,
            });
        }
        None => {
            let branch = match (mode, place) {
                (SubstMode::Function { .. }, Place::Operand) => Place::Branch,
                (SubstMode::Function { .. }, Place::Outside)
                    if holds_kept_condition(&cond_res.term, context)? =>
                {
                    Place::OutsideBranch
                }
                _ => place,
            };
            work.push(SubstStep::PiecewiseBoth { place });
            work.push(SubstStep::Visit {
                node: else_branch,
                place: branch,
            });
            work.push(SubstStep::Visit {
                node: then_branch,
                place: branch,
            });
        }
    }
    Ok(())
}

/// Whether `cond` holds a `piecewise` inside a `defined`, a `substitute` or a
/// `derivative`. A condition that has no truth value at some point is kept there, so
/// `cond` can be undecided for this reason alone.
fn holds_kept_condition(cond: &Term, context: &mut Context) -> Result<bool> {
    let mut nodes = vec![(cond, false)];
    while let Some((node, inside)) = nodes.pop() {
        context.charge(SUBS_CHARGE)?;
        if inside && node.as_call() == Some("piecewise") {
            return Ok(true);
        }
        let inside = inside
            || matches!(node.as_call(), Some("substitute" | "derivative"))
            || matches!(node.as_condition(), Some((CondShape::Defined, _)));
        nodes.extend(node.children().iter().map(|child| (child, inside)));
    }
    Ok(false)
}

fn finish_piecewise_both(
    place: Place,
    mode: SubstMode,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let mut else_res = pop_one(results)?;
    let mut then_res = pop_one(results)?;
    let cond_res = pop_one(results)?;
    let [cond, then, other] = [&cond_res, &then_res, &else_res].map(can_have_value);
    if place.allows_no_value() && !(cond && (then || other)) {
        results.push(no_value(context)?);
        return Ok(());
    }
    if !then && !other {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "no branch of a `piecewise` has a value after the substitution",
        ));
    }
    // The term of such a branch can cancel, so it is not kept.
    for branch in [&mut then_res, &mut else_res] {
        if !can_have_value(branch) {
            *branch = no_value(context)?;
        }
    }
    let condition = if place == Place::Defined || matches!(mode, SubstMode::TermOnly) {
        Term::truth(true, context)?
    } else {
        domain::combine_piecewise_condition(
            &cond_res.condition,
            &cond_res.term,
            &then_res.condition,
            &else_res.condition,
            context,
        )?
    };
    let term = if matches!(mode, SubstMode::Function { .. })
        && place.is_outside()
        && then_res.term.equals(&else_res.term, context)?
    {
        then_res.term
    } else {
        Term::piecewise(&cond_res.term, &then_res.term, &else_res.term, context)?
    };
    results.push(SubstResult { term, condition });
    Ok(())
}

/// Whether the part can have a value: its condition is not `false`.
fn can_have_value(part: &SubstResult) -> bool {
    domain::is_truth(&part.condition) != Some(false)
}

fn finish_derivative(
    variable: &str,
    place: Place,
    mode: SubstMode,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let order_res = pop_one(results)?;
    let expr_res = pop_one(results)?;
    if place.allows_no_value() && !(can_have_value(&order_res) && can_have_value(&expr_res)) {
        results.push(no_value(context)?);
        return Ok(());
    }
    let term = Term::derivative(&expr_res.term, variable, &order_res.term, context)?;
    let condition = if place == Place::Defined || matches!(mode, SubstMode::TermOnly) {
        Term::truth(true, context)?
    } else {
        let is_zero_order = order_res.term.as_number().is_some_and(Rational::is_zero);
        let mut parts = Vec::with_capacity(2);
        if is_zero_order {
            parts.push(expr_res.condition);
        } else {
            parts.push(Term::defined(&term, context)?);
        }
        parts.push(order_res.condition);
        domain::conjoin(&parts, context)?
    };
    results.push(SubstResult { term, condition });
    Ok(())
}

fn finish_substitute(
    inner_names: Vec<&str>,
    place: Place,
    mode: SubstMode,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let rhs_results = pop_n(results, inner_names.len())?;
    let target_res = pop_one(results)?;
    let value = can_have_value(&target_res) && rhs_results.iter().all(can_have_value);
    if place.allows_no_value() && !value {
        results.push(no_value(context)?);
        return Ok(());
    }
    let mut inner_pairs = Vec::with_capacity(inner_names.len());
    let mut cond_parts = Vec::with_capacity(inner_names.len().saturating_add(1));
    for (name, res) in inner_names.into_iter().zip(rhs_results) {
        inner_pairs.push((name, res.term));
        cond_parts.push(res.condition);
    }
    let term = Term::substitute(&target_res.term, &inner_pairs, context)?;
    let condition = if place == Place::Defined || matches!(mode, SubstMode::TermOnly) {
        Term::truth(true, context)?
    } else {
        cond_parts.push(Term::defined(&term, context)?);
        domain::conjoin(&cond_parts, context)?
    };
    results.push(SubstResult { term, condition });
    Ok(())
}

fn finish_connective(
    is_and: bool,
    count: usize,
    place: Place,
    results: &mut Vec<SubstResult>,
    context: &mut Context,
) -> Result<()> {
    let items = pop_n(results, count)?;
    let terms: Vec<Term> = items.iter().map(|item| item.term.clone()).collect();
    let combined = if is_and {
        Term::and(&terms, context)?
    } else {
        Term::or(&terms, context)?
    };
    let absorbing = !is_and;
    if domain::is_truth(&combined) == Some(absorbing) {
        let condition = Term::truth(true, context)?;
        results.push(SubstResult {
            term: combined,
            condition,
        });
        return Ok(());
    }
    let mut all_true = true;
    for item in &items {
        context.charge(SUBS_CHARGE)?;
        if domain::is_truth(&item.condition) != Some(true) {
            all_true = false;
        }
    }
    if all_true {
        let condition = Term::truth(true, context)?;
        results.push(SubstResult {
            term: combined,
            condition,
        });
        return Ok(());
    }
    if place == Place::Defined {
        // An operand with a value can still decide the connective unless it is the
        // literal that decides nothing.
        let decides = |item| can_have_value(item) && domain::is_truth(&item.term) != Some(is_and);
        let condition = Term::truth(items.iter().any(decides), context)?;
        results.push(SubstResult {
            term: combined,
            condition,
        });
        return Ok(());
    }
    let mut disjuncts = Vec::with_capacity(items.len().saturating_add(1));
    let mut all_conds = Vec::with_capacity(items.len());
    for item in items {
        let guard = if is_and {
            Term::not(&item.term, context)?
        } else {
            item.term
        };
        disjuncts.push(Term::and(&[guard, item.condition.clone()], context)?);
        all_conds.push(item.condition);
    }
    disjuncts.push(domain::conjoin(&all_conds, context)?);
    let condition = Term::or(&disjuncts, context)?;
    results.push(SubstResult {
        term: combined,
        condition,
    });
    Ok(())
}

fn active_frame<'a, 's>(frames: &'a [Frame<'s>]) -> Result<&'a Frame<'s>> {
    frames
        .last()
        .ok_or_else(|| domain::internal("empty binding stack in substitution"))
}

/// Pushes the frame of the first operand of a formal call that binds, or
/// differentiates by, the symbols `bound`.
fn push_frame(
    frames: &mut Vec<Frame<'_>>,
    bindings: BindingMap,
    bound: &BTreeSet<&str>,
    context: &mut Context,
) -> Result<()> {
    let outer = &active_frame(frames)?.scope;
    let scope = if outer.is_empty() {
        Assumptions::new()
    } else {
        let bound = bound.iter().copied().map(String::from).collect();
        outer.without(&bound, context)?
    };
    let scope = Cow::Owned(scope);
    frames.push(Frame { bindings, scope });
    Ok(())
}

fn pop_one(results: &mut Vec<SubstResult>) -> Result<SubstResult> {
    results
        .pop()
        .ok_or_else(|| domain::internal("missing operand on substitution result stack"))
}

fn pop_n(results: &mut Vec<SubstResult>, count: usize) -> Result<Vec<SubstResult>> {
    if results.len() < count {
        return Err(domain::internal(
            "result stack underflow in substitution engine",
        ));
    }
    let start = results.len() - count;
    Ok(results.split_off(start))
}
