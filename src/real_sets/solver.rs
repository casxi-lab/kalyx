//! Univariate rational inequality solver and iterative boolean condition
//! solver over $\mathbb{R}$.

use std::cmp::Ordering;

use crate::algebra::RationalFunction;
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::{RealAlgebraic, isolate_real_roots};
use crate::term::{CondShape, Relation, Term};
use crate::{Completeness, Context, Error, ErrorKind, FaultKind, LimitField, LimitScope, Result};

use super::interval::{RealInterval, RealSet, push_merged_interval};
use super::relation::RealRelation;
use super::{Endpoint, internal};

/// Solves a univariate real inequality or boolean condition in `variable`.
///
/// Alias for [`solve_condition`].
///
/// # Errors
///
/// See [`solve_condition`].
pub fn solve_inequality(
    condition: &Term,
    variable: &str,
    context: &mut Context,
) -> Result<RealRelation> {
    solve_condition(condition, variable, context)
}

/// Solves a univariate real condition term (`true`, `false`, comparisons
/// `u REL v`, and boolean combinations `and`, `or`, `not`) over `variable`.
///
/// - Univariate rational comparisons over $\mathbb{Q}(\mathrm{variable})$ are
///   solved exactly via [`RationalFunction::from_term`] (preserving removable
///   denominator holes in `domain`), real root isolation, and exact rational
///   sample-point sign analysis, yielding [`Completeness::Complete`].
/// - Comparisons containing transcendental or non-rational atoms (such as
///   `sin(x) > 0`) and predicate/definedness conditions return
///   [`Completeness::Unsolved`] while retaining the residual condition;
///   combining complete and unsolved relations via `and`/`or` produces
///   [`Completeness::PartialWithResidual`] under conservative
///   [`Completeness::and`].
///
/// Traversal over boolean trees uses an explicit heap stack with no native
/// recursion. Temporary context storage is restored on both success and error.
///
/// # Errors
///
/// Returns `Fault(Syntax)` when `condition` is not a condition term or
/// `variable` is not a valid symbol name, `Fault(Unsupported)` when `variable`
/// is a reserved name, `Fault(UnknownSymbol)` when an expression references a
/// symbol other than `variable`, `Fault(DivisionByZero)` when a rational
/// subexpression divides by an identically zero denominator, `ResourceLimit`,
/// `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)`.
pub fn solve_condition(
    condition: &Term,
    variable: &str,
    context: &mut Context,
) -> Result<RealRelation> {
    let mark = context.mark();
    let result = solve_condition_inner(condition, variable, context);
    context.restore(mark);
    result
}

enum EvalFrame<'a> {
    Visit(&'a Term),
    ApplyNot,
    ApplyAnd(usize),
    ApplyOr(usize),
}

fn solve_condition_inner(
    condition: &Term,
    variable: &str,
    context: &mut Context,
) -> Result<RealRelation> {
    let ring = PolynomialRing::new(Rationals, variable, context)?;
    if !condition.is_condition() {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "real relation solver requires a condition term",
        ));
    }
    context.check(LimitField::Depth, condition.depth())?;
    context.charge(1)?;

    let mut stack: Vec<EvalFrame<'_>> = vec![EvalFrame::Visit(condition)];
    let mut values: Vec<RealRelation> = Vec::new();
    let mut values_storage = Storage::ZERO;

    while let Some(frame) = stack.pop() {
        context.charge(1)?;
        match frame {
            EvalFrame::Visit(term) => {
                let Some((shape, children)) = term.as_condition() else {
                    return Err(internal("expected condition term during traversal"));
                };
                match shape {
                    CondShape::Truth(value) => {
                        let domain = RealSet::reals_inner(context)?;
                        let solutions = if *value {
                            domain.clone()
                        } else {
                            RealSet::empty_inner(context)?
                        };
                        let rel = RealRelation::from_parts(
                            ring.variable(),
                            solutions,
                            domain,
                            Completeness::Complete,
                            None,
                            context,
                        )?;
                        push_value(&mut values, &mut values_storage, rel, stack.len(), context)?;
                    }
                    CondShape::Comparison(op) => {
                        let [left, right] = children else {
                            return Err(internal("comparison condition must have two operands"));
                        };
                        let rel = solve_comparison(&ring, term, *op, left, right, context)?;
                        push_value(&mut values, &mut values_storage, rel, stack.len(), context)?;
                    }
                    CondShape::Predicate(_) | CondShape::Defined => {
                        for child in children {
                            check_only_variable(child, ring.variable(), context)?;
                        }
                        let solutions = RealSet::empty_inner(context)?;
                        let domain = RealSet::reals_inner(context)?;
                        let rel = RealRelation::from_parts(
                            ring.variable(),
                            solutions,
                            domain,
                            Completeness::Unsolved,
                            Some(term.clone()),
                            context,
                        )?;
                        push_value(&mut values, &mut values_storage, rel, stack.len(), context)?;
                    }
                    CondShape::Not => {
                        let [inner] = children else {
                            return Err(internal("negation condition must have one operand"));
                        };
                        stack.push(EvalFrame::ApplyNot);
                        stack.push(EvalFrame::Visit(inner));
                        check_stack_storage(stack.len(), values_storage, context)?;
                    }
                    CondShape::And => {
                        if children.is_empty() {
                            return Err(internal("conjunction condition must have operands"));
                        }
                        stack.push(EvalFrame::ApplyAnd(children.len()));
                        for child in children.iter().rev() {
                            stack.push(EvalFrame::Visit(child));
                        }
                        check_stack_storage(stack.len(), values_storage, context)?;
                    }
                    CondShape::Or => {
                        if children.is_empty() {
                            return Err(internal("disjunction condition must have operands"));
                        }
                        stack.push(EvalFrame::ApplyOr(children.len()));
                        for child in children.iter().rev() {
                            stack.push(EvalFrame::Visit(child));
                        }
                        check_stack_storage(stack.len(), values_storage, context)?;
                    }
                }
            }
            EvalFrame::ApplyNot => {
                let Some(inner) = values.pop() else {
                    return Err(internal("missing operand for condition negation"));
                };
                values_storage = subtract_storage(values_storage, inner.storage());
                let negated = inner.not_inner(context)?;
                push_value(
                    &mut values,
                    &mut values_storage,
                    negated,
                    stack.len(),
                    context,
                )?;
            }
            EvalFrame::ApplyAnd(count) => {
                if count == 0 || values.len() < count {
                    return Err(internal("missing operands for condition conjunction"));
                }
                let start = values.len() - count;
                let group = values.split_off(start);
                for item in &group {
                    values_storage = subtract_storage(values_storage, item.storage());
                }
                let mut iter = group.into_iter();
                let Some(mut acc) = iter.next() else {
                    return Err(internal("empty conjunction operand group"));
                };
                for next in iter {
                    acc = acc.and_inner(&next, context)?;
                }
                push_value(&mut values, &mut values_storage, acc, stack.len(), context)?;
            }
            EvalFrame::ApplyOr(count) => {
                if count == 0 || values.len() < count {
                    return Err(internal("missing operands for condition disjunction"));
                }
                let start = values.len() - count;
                let group = values.split_off(start);
                for item in &group {
                    values_storage = subtract_storage(values_storage, item.storage());
                }
                let mut iter = group.into_iter();
                let Some(mut acc) = iter.next() else {
                    return Err(internal("empty disjunction operand group"));
                };
                for next in iter {
                    acc = acc.or_inner(&next, context)?;
                }
                push_value(&mut values, &mut values_storage, acc, stack.len(), context)?;
            }
        }
    }

    if values.len() != 1 {
        return Err(internal("condition traversal ended with malformed stack"));
    }
    let Some(result) = values.pop() else {
        return Err(internal("condition traversal produced no result"));
    };
    result.check_storage_exact(context)?;
    Ok(result)
}

fn push_value(
    values: &mut Vec<RealRelation>,
    values_storage: &mut Storage,
    relation: RealRelation,
    stack_len: usize,
    context: &Context,
) -> Result<()> {
    *values_storage = values_storage.saturating_add(relation.storage());
    check_stack_storage(stack_len, *values_storage, context)?;
    values.push(relation);
    Ok(())
}

fn check_stack_storage(stack_len: usize, values_storage: Storage, context: &Context) -> Result<()> {
    let stack_nodes = stack_len as u64;
    let stack_bytes = stack_nodes.saturating_mul(16);
    let total = values_storage.saturating_add(Storage::new(stack_nodes, stack_bytes));
    context.check_storage(total, LimitScope::Temporary)
}

const fn subtract_storage(total: Storage, removed: Storage) -> Storage {
    Storage::new(
        total.nodes.saturating_sub(removed.nodes),
        total.bytes.saturating_sub(removed.bytes),
    )
}

fn check_only_variable(term: &Term, variable: &str, context: &mut Context) -> Result<()> {
    let symbols = term.free_symbols(context)?;
    for sym in &symbols {
        context.charge(1)?;
        if sym != variable {
            return Err(Error::new(
                FaultKind::UnknownSymbol,
                None,
                "expression contains a symbol other than the relation variable",
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CritKind {
    Zero,
    Excluded,
}

fn solve_comparison(
    ring: &PolynomialRing<Rationals>,
    condition: &Term,
    relation: Relation,
    left: &Term,
    right: &Term,
    context: &mut Context,
) -> Result<RealRelation> {
    check_only_variable(left, ring.variable(), context)?;
    check_only_variable(right, ring.variable(), context)?;

    let left_rf = match RationalFunction::from_term(ring, left, context) {
        Ok(rf) => Some(rf),
        Err(err) if err.kind() == ErrorKind::Fault(FaultKind::NotPolynomial) => None,
        Err(err) => return Err(err),
    };
    let right_rf = match RationalFunction::from_term(ring, right, context) {
        Ok(rf) => Some(rf),
        Err(err) if err.kind() == ErrorKind::Fault(FaultKind::NotPolynomial) => None,
        Err(err) => return Err(err),
    };

    let (Some(rf_l), Some(rf_r)) = (left_rf, right_rf) else {
        let solutions = RealSet::empty_inner(context)?;
        let domain = RealSet::reals_inner(context)?;
        return RealRelation::from_parts(
            ring.variable(),
            solutions,
            domain,
            Completeness::Unsolved,
            Some(condition.clone()),
            context,
        );
    };

    // Form u - v = (p_l * q_r - p_r * q_l) / (q_l * q_r), preserving all
    // denominator conditions (including removable holes) from both sides.
    let lhs_scaled = ring.multiply(rf_l.numerator(), rf_r.denominator(), context)?;
    let rhs_scaled = ring.multiply(rf_r.numerator(), rf_l.denominator(), context)?;
    let diff_num = ring.subtract(&lhs_scaled, &rhs_scaled, context)?;
    let diff_den = ring.multiply(rf_l.denominator(), rf_r.denominator(), context)?;

    let mut all_conditions: Vec<Polynomial<Rationals>> =
        Vec::with_capacity(rf_l.conditions().len() + rf_r.conditions().len());
    for cond in rf_l.conditions() {
        all_conditions.push(cond.clone());
    }
    for cond in rf_r.conditions() {
        all_conditions.push(cond.clone());
    }

    let diff_rf =
        RationalFunction::from_polynomials(ring, &diff_num, &diff_den, &all_conditions, context)?;

    // Collect and sort all real roots of all excluded denominator conditions.
    let mut excluded: Vec<RealAlgebraic> = Vec::new();
    let mut excluded_storage = Storage::ZERO;
    for cond in diff_rf.conditions() {
        collect_poly_real_roots(ring, cond, &mut excluded, &mut excluded_storage, context)?;
    }
    sort_and_dedup_algebraics(&mut excluded, context)?;
    let domain = build_domain_excluding(&excluded, context)?;

    let num = diff_rf.numerator();
    let den = diff_rf.denominator();

    if num.is_zero() {
        let solutions = if relation_accepts_zero(relation) {
            domain.clone()
        } else {
            RealSet::empty_inner(context)?
        };
        return RealRelation::from_parts(
            ring.variable(),
            solutions,
            domain,
            Completeness::Complete,
            None,
            context,
        );
    }

    // Collect sorted real roots of the reduced numerator.
    let mut num_roots: Vec<RealAlgebraic> = Vec::new();
    let mut num_roots_storage = Storage::ZERO;
    if num.degree().is_some_and(|d| d >= 1) {
        collect_poly_real_roots(ring, num, &mut num_roots, &mut num_roots_storage, context)?;
    }

    // Merge sorted `num_roots` and sorted `excluded` into strictly ascending
    // critical points; `Excluded` takes precedence over `Zero` on ties.
    let critical = merge_critical_points(&num_roots, &excluded, context)?;

    if critical.is_empty() {
        let sample = Rational::from(0_i64);
        let is_pos = evaluate_ratio_sign_positive(ring, num, den, &sample, context)?;
        let solutions = if relation_accepts_sign(relation, is_pos) {
            RealSet::reals_inner(context)?
        } else {
            RealSet::empty_inner(context)?
        };
        return RealRelation::from_parts(
            ring.variable(),
            solutions,
            domain,
            Completeness::Complete,
            None,
            context,
        );
    }

    let mut sol_intervals: Vec<RealInterval> = Vec::new();
    let mut sol_storage = Storage::new(1, 4);
    let one = Rational::from(1_i64);

    let count = critical.len();
    let mut idx = 0_usize;
    while idx <= count {
        context.charge(1)?;
        let (lo_ep, hi_ep, sample) = if idx == 0 {
            let first = &critical[0].0;
            let (l, _) = first.isolating_interval();
            let s = l.subtract(&one, context)?;
            (
                Endpoint::NegativeInfinity,
                Endpoint::Finite(first.clone()),
                s,
            )
        } else if idx == count {
            let last = &critical[count - 1].0;
            let (_, u) = last.isolating_interval();
            let s = u.add(&one, context)?;
            (
                Endpoint::Finite(last.clone()),
                Endpoint::PositiveInfinity,
                s,
            )
        } else {
            let left_pt = &critical[idx - 1].0;
            let right_pt = &critical[idx].0;
            let s = rational_between(ring, left_pt, right_pt, context)?;
            (
                Endpoint::Finite(left_pt.clone()),
                Endpoint::Finite(right_pt.clone()),
                s,
            )
        };

        let is_pos = evaluate_ratio_sign_positive(ring, num, den, &sample, context)?;
        if relation_accepts_sign(relation, is_pos) {
            let open_piece = RealInterval::from_validated(lo_ep, false, hi_ep, false);
            push_merged_interval(&mut sol_intervals, &mut sol_storage, open_piece, context)?;
        }

        if idx < count && critical[idx].1 == CritKind::Zero && relation_accepts_zero(relation) {
            let pt = critical[idx].0.clone();
            let point_piece = RealInterval::from_validated(
                Endpoint::Finite(pt.clone()),
                true,
                Endpoint::Finite(pt),
                true,
            );
            push_merged_interval(&mut sol_intervals, &mut sol_storage, point_piece, context)?;
        }

        idx += 1;
    }

    let solutions = RealSet::from_canonical(sol_intervals);
    solutions.check_storage_exact(context)?;
    RealRelation::from_parts(
        ring.variable(),
        solutions,
        domain,
        Completeness::Complete,
        None,
        context,
    )
}

const fn relation_accepts_zero(relation: Relation) -> bool {
    matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)
}

const fn relation_accepts_sign(relation: Relation, positive: bool) -> bool {
    match relation {
        Relation::Eq => false,
        Relation::Ne => true,
        Relation::Lt | Relation::Le => !positive,
        Relation::Gt | Relation::Ge => positive,
    }
}

fn evaluate_ratio_sign_positive(
    ring: &PolynomialRing<Rationals>,
    num: &Polynomial<Rationals>,
    den: &Polynomial<Rationals>,
    point: &Rational,
    context: &mut Context,
) -> Result<bool> {
    let nv = ring.evaluate(num, point, context)?;
    let dv = ring.evaluate(den, point, context)?;
    if nv.is_zero() || dv.is_zero() {
        return Err(internal(
            "rational sample point hit a numerator or denominator root",
        ));
    }
    Ok(nv.is_positive() == dv.is_positive())
}

fn collect_poly_real_roots(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    out: &mut Vec<RealAlgebraic>,
    out_storage: &mut Storage,
    context: &mut Context,
) -> Result<()> {
    let isolated = isolate_real_roots(ring, poly, context)?;
    for (idx, root) in isolated.roots().iter().enumerate() {
        context.charge(1)?;
        let alg = match root.rational() {
            Some(q) => RealAlgebraic::from_rational(q, context)?,
            None => RealAlgebraic::from_root(poly, idx as u64, context)?,
        };
        *out_storage = out_storage.saturating_add(alg.storage());
        context.check_storage(*out_storage, LimitScope::Temporary)?;
        out.push(alg);
    }
    Ok(())
}

/// Iterative bottom-up merge sort and deduplication of canonical
/// [`RealAlgebraic`] values.
fn sort_and_dedup_algebraics(values: &mut Vec<RealAlgebraic>, context: &mut Context) -> Result<()> {
    let n = values.len();
    if n <= 1 {
        return Ok(());
    }

    let mut scratch: Vec<RealAlgebraic> = Vec::with_capacity(n);
    let mut width = 1_usize;
    while width < n {
        scratch.clear();
        let mut scratch_storage = Storage::ZERO;
        let mut left = 0_usize;
        while left < n {
            let mid = (left + width).min(n);
            let right = (left + 2 * width).min(n);
            let mut i = left;
            let mut j = mid;
            while i < mid && j < right {
                context.charge(1)?;
                let chosen = if values[i].compare(&values[j], context)? != Ordering::Greater {
                    let v = values[i].clone();
                    i += 1;
                    v
                } else {
                    let v = values[j].clone();
                    j += 1;
                    v
                };
                scratch_storage = scratch_storage.saturating_add(chosen.storage());
                context.check_storage(scratch_storage, LimitScope::Temporary)?;
                scratch.push(chosen);
            }
            while i < mid {
                context.charge(1)?;
                let v = values[i].clone();
                scratch_storage = scratch_storage.saturating_add(v.storage());
                context.check_storage(scratch_storage, LimitScope::Temporary)?;
                scratch.push(v);
                i += 1;
            }
            while j < right {
                context.charge(1)?;
                let v = values[j].clone();
                scratch_storage = scratch_storage.saturating_add(v.storage());
                context.check_storage(scratch_storage, LimitScope::Temporary)?;
                scratch.push(v);
                j += 1;
            }
            left += 2 * width;
        }
        std::mem::swap(values, &mut scratch);
        width = width.saturating_mul(2);
    }

    let mut unique: Vec<RealAlgebraic> = Vec::with_capacity(values.len());
    let mut unique_storage = Storage::ZERO;
    for value in values.drain(..) {
        context.charge(1)?;
        let is_dup = match unique.last() {
            Some(prev) => prev.equals(&value, context)?,
            None => false,
        };
        if !is_dup {
            unique_storage = unique_storage.saturating_add(value.storage());
            context.check_storage(unique_storage, LimitScope::Temporary)?;
            unique.push(value);
        }
    }
    *values = unique;
    Ok(())
}

fn build_domain_excluding(excluded: &[RealAlgebraic], context: &mut Context) -> Result<RealSet> {
    if excluded.is_empty() {
        return RealSet::reals_inner(context);
    }
    let mut intervals: Vec<RealInterval> = Vec::with_capacity(excluded.len() + 1);
    let mut temp_storage = Storage::new(1, 4);

    let first = RealInterval::from_validated(
        Endpoint::NegativeInfinity,
        false,
        Endpoint::Finite(excluded[0].clone()),
        false,
    );
    temp_storage = temp_storage.saturating_add(first.storage());
    context.check_storage(temp_storage, LimitScope::Temporary)?;
    intervals.push(first);

    let mut idx = 1_usize;
    while idx < excluded.len() {
        context.charge(1)?;
        let piece = RealInterval::from_validated(
            Endpoint::Finite(excluded[idx - 1].clone()),
            false,
            Endpoint::Finite(excluded[idx].clone()),
            false,
        );
        temp_storage = temp_storage.saturating_add(piece.storage());
        context.check_storage(temp_storage, LimitScope::Temporary)?;
        intervals.push(piece);
        idx += 1;
    }

    let last = RealInterval::from_validated(
        Endpoint::Finite(excluded[excluded.len() - 1].clone()),
        false,
        Endpoint::PositiveInfinity,
        false,
    );
    temp_storage = temp_storage.saturating_add(last.storage());
    context.check_storage(temp_storage, LimitScope::Temporary)?;
    intervals.push(last);

    let set = RealSet::from_canonical(intervals);
    set.check_storage_exact(context)?;
    Ok(set)
}

fn merge_critical_points(
    num_roots: &[RealAlgebraic],
    excluded: &[RealAlgebraic],
    context: &mut Context,
) -> Result<Vec<(RealAlgebraic, CritKind)>> {
    let mut merged: Vec<(RealAlgebraic, CritKind)> =
        Vec::with_capacity(num_roots.len() + excluded.len());
    let mut temp_storage = Storage::ZERO;
    let mut i = 0_usize;
    let mut j = 0_usize;

    while i < num_roots.len() && j < excluded.len() {
        context.charge(1)?;
        match num_roots[i].compare(&excluded[j], context)? {
            Ordering::Less => {
                let pt = num_roots[i].clone();
                temp_storage = temp_storage.saturating_add(pt.storage());
                context.check_storage(temp_storage, LimitScope::Temporary)?;
                merged.push((pt, CritKind::Zero));
                i += 1;
            }
            Ordering::Greater => {
                let pt = excluded[j].clone();
                temp_storage = temp_storage.saturating_add(pt.storage());
                context.check_storage(temp_storage, LimitScope::Temporary)?;
                merged.push((pt, CritKind::Excluded));
                j += 1;
            }
            Ordering::Equal => {
                // Excluded takes precedence over Zero (e.g. (x - 1)^2 / (x - 1)).
                let pt = excluded[j].clone();
                temp_storage = temp_storage.saturating_add(pt.storage());
                context.check_storage(temp_storage, LimitScope::Temporary)?;
                merged.push((pt, CritKind::Excluded));
                i += 1;
                j += 1;
            }
        }
    }

    while i < num_roots.len() {
        context.charge(1)?;
        let pt = num_roots[i].clone();
        temp_storage = temp_storage.saturating_add(pt.storage());
        context.check_storage(temp_storage, LimitScope::Temporary)?;
        merged.push((pt, CritKind::Zero));
        i += 1;
    }

    while j < excluded.len() {
        context.charge(1)?;
        let pt = excluded[j].clone();
        temp_storage = temp_storage.saturating_add(pt.storage());
        context.check_storage(temp_storage, LimitScope::Temporary)?;
        merged.push((pt, CritKind::Excluded));
        j += 1;
    }

    Ok(merged)
}

/// Finds an exact rational `s` strictly between two ordered real algebraic
/// numbers `a < b`.
pub(crate) fn rational_between(
    ring: &PolynomialRing<Rationals>,
    a: &RealAlgebraic,
    b: &RealAlgebraic,
    context: &mut Context,
) -> Result<Rational> {
    let (al_ref, au_ref) = a.isolating_interval();
    let (bl_ref, bu_ref) = b.isolating_interval();
    let a_irr = a.as_rational().is_none();
    let b_irr = b.as_rational().is_none();

    match au_ref.compare(bl_ref, context)? {
        Ordering::Less => return midpoint(au_ref, bl_ref, context),
        Ordering::Equal if a_irr && b_irr => return Ok(au_ref.clone()),
        Ordering::Equal | Ordering::Greater => {}
    }

    let mut al = al_ref.clone();
    let mut au = au_ref.clone();
    let mut bl = bl_ref.clone();
    let mut bu = bu_ref.clone();

    let ma = if a_irr {
        Some(a.minimal_polynomial(ring, context)?)
    } else {
        None
    };
    let mb = if b_irr {
        Some(b.minimal_polynomial(ring, context)?)
    } else {
        None
    };
    let mut a_left_sign: Option<bool> = None;
    let mut b_left_sign: Option<bool> = None;

    loop {
        context.charge(1)?;
        match au.compare(&bl, context)? {
            Ordering::Less => return midpoint(&au, &bl, context),
            Ordering::Equal if a_irr && b_irr => return Ok(au),
            Ordering::Equal | Ordering::Greater => {}
        }

        if let Some(poly) = &ma {
            a_left_sign = Some(bisect_irreducible_in_ring(
                ring,
                poly,
                &mut al,
                &mut au,
                a_left_sign,
                context,
            )?);
            if au.compare(&bl, context)? == Ordering::Less {
                return midpoint(&au, &bl, context);
            }
        }
        if let Some(poly) = &mb {
            b_left_sign = Some(bisect_irreducible_in_ring(
                ring,
                poly,
                &mut bl,
                &mut bu,
                b_left_sign,
                context,
            )?);
        }

        let temp = al
            .storage()
            .saturating_add(au.storage())
            .saturating_add(bl.storage())
            .saturating_add(bu.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    }
}

fn bisect_irreducible_in_ring(
    ring: &PolynomialRing<Rationals>,
    minpoly: &Polynomial<Rationals>,
    lower: &mut Rational,
    upper: &mut Rational,
    known_left_pos: Option<bool>,
    context: &mut Context,
) -> Result<bool> {
    let left_pos = match known_left_pos {
        Some(pos) => pos,
        None => {
            let val = ring.evaluate(minpoly, lower, context)?;
            if val.is_zero() {
                return Err(internal(
                    "irreducible degree >= 2 polynomial vanished at rational endpoint",
                ));
            }
            val.is_positive()
        }
    };
    let mid = midpoint(lower, upper, context)?;
    let mid_val = ring.evaluate(minpoly, &mid, context)?;
    if mid_val.is_zero() {
        return Err(internal(
            "irreducible degree >= 2 polynomial vanished at rational midpoint",
        ));
    }
    if left_pos == mid_val.is_positive() {
        *lower = mid;
    } else {
        *upper = mid;
    }
    Ok(left_pos)
}

fn midpoint(a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
    let sum = a.add(b, context)?;
    let two = Rational::from(2_i64);
    sum.divide(&two, context)
}
