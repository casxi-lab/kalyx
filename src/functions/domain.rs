//! Registry-driven call domains and condition helpers for function values.
//!
//! Domain construction never reads assumption scopes: it dispatches exclusively
//! through `registry::record(id)` and `registry::items(id).domain` and inspects
//! exact literal shapes of the canonical arguments.

use std::cmp::Ordering;

use crate::number::{Integer, Rational};
use crate::registry::{self, FunctionDomain, FunctionId, FunctionRecord, FunctionRole};
use crate::term::{CondShape, Relation, Term, TermKind};
use crate::{Context, Error, FaultKind, Result};

use super::witness;

/// Returns `Some(v)` if `term` is the truth literal `true` or `false`, and
/// `None` otherwise.
#[must_use]
pub(super) fn is_truth(term: &Term) -> Option<bool> {
    match term.as_condition() {
        Some((CondShape::Truth(value), _)) => Some(*value),
        _ => None,
    }
}

/// Conjoins zero or more canonical conditions: `true` for empty, a charged
/// clone for one element, and `Term::and` for two or more elements.
pub(super) fn conjoin(conditions: &[Term], context: &mut Context) -> Result<Term> {
    match conditions {
        [] => Term::truth(true, context),
        [only] => {
            context.charge(1)?;
            Ok(only.clone())
        }
        many => Term::and(many, context),
    }
}

/// Combines the domain condition `c_dom` of a `piecewise` condition `cond`
/// with its branch domain conditions `then_cond` and `else_cond`:
/// `and(c_dom, or(and(cond, then_cond), and(not(cond), else_cond)))`.
pub(super) fn combine_piecewise_condition(
    c_dom: &Term,
    cond: &Term,
    then_cond: &Term,
    else_cond: &Term,
    context: &mut Context,
) -> Result<Term> {
    let then_guard = Term::and(&[cond.clone(), then_cond.clone()], context)?;
    let not_cond = Term::not(cond, context)?;
    let else_guard = Term::and(&[not_cond, else_cond.clone()], context)?;
    let branches = Term::or(&[then_guard, else_guard], context)?;
    Term::and(&[c_dom.clone(), branches], context)
}

/// Computes the domain condition of a call of the registered function `id`
/// with `record` and canonical arguments `args`.
///
/// Dispatches exclusively on `registry::items(id).domain` and locates
/// arguments by scanning `record.roles[..record.arity]`.
pub(super) fn call_domain(
    id: FunctionId,
    record: &FunctionRecord,
    args: &[Term],
    context: &mut Context,
) -> Result<Term> {
    let domain = registry::items(id).domain;
    match domain {
        FunctionDomain::Total => Term::truth(true, context),
        FunctionDomain::Nonzero => {
            let operand = role_arg(record, args, FunctionRole::Operand)?;
            nonzero_domain(operand, context)
        }
        FunctionDomain::CosineNonzero => {
            let operand = role_arg(record, args, FunctionRole::Operand)?;
            #[cfg(test)]
            let () = super::build::record_term_call();
            let cos_u = Term::call("cos", std::slice::from_ref(operand), context)?;
            nonzero_domain(&cos_u, context)
        }
        FunctionDomain::Real => {
            let operand = role_arg(record, args, FunctionRole::Operand)?;
            if is_exact_real(operand) {
                Term::truth(true, context)
            } else if is_exact_nonreal(operand) {
                Term::truth(false, context)
            } else {
                Term::property("real", operand, context)
            }
        }
        FunctionDomain::RealUnitInterval => {
            let operand = role_arg(record, args, FunctionRole::Operand)?;
            real_unit_interval_domain(operand, context)
        }
        FunctionDomain::PositiveDegree => {
            let degree = role_arg(record, args, FunctionRole::Degree)?;
            positive_degree_domain(degree, context)
        }
        FunctionDomain::Empty => Err(internal("function registry record has empty domain slot")),
    }
}

/// Extracts `b != 0` conditions for strict negative-exponent bases occurring
/// inside an unconditionally strict condition atom (a comparison or property
/// predicate, optionally wrapped in leading `not`s).
pub(super) fn strict_neg_base_conds(cond: &Term, context: &mut Context) -> Result<Vec<Term>> {
    let mut current = cond;
    while let Some((CondShape::Not, children)) = current.as_condition() {
        context.charge(1)?;
        let Some(inner) = children.first() else {
            return Err(internal("a `not` condition has no child"));
        };
        current = inner;
    }
    let Some((shape, children)) = current.as_condition() else {
        return Err(internal("expected a condition in strict_neg_base_conds"));
    };
    match shape {
        CondShape::Comparison(_) | CondShape::Predicate(_) => {
            let bases = witness::strict_negative_bases(children, context)?;
            nonzero_conditions(&bases, context)
        }
        CondShape::And | CondShape::Or | CondShape::Defined | CondShape::Truth(_) => Ok(Vec::new()),
        _ => Err(internal(
            "unexpected condition shape in strict_neg_base_conds",
        )),
    }
}

/// Builds `[b != 0, ...]` for each base in `bases`.
pub(super) fn nonzero_conditions(bases: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    if bases.is_empty() {
        return Ok(Vec::new());
    }
    let zero = Term::number(Rational::from(0_i64), context)?;
    let mut conds = Vec::with_capacity(bases.len());
    for base in bases {
        conds.push(Term::comparison(Relation::Ne, base, &zero, context)?);
    }
    Ok(conds)
}

/// Locates the argument with `target` role by scanning `record.roles[..record.arity]`.
fn role_arg<'a>(
    record: &FunctionRecord,
    args: &'a [Term],
    target: FunctionRole,
) -> Result<&'a Term> {
    let limit = record.arity.min(record.roles.len());
    let mut index = 0;
    while index < limit {
        if record.roles[index] == target {
            return args
                .get(index)
                .ok_or_else(|| internal("call arguments shorter than registry role index"));
        }
        index += 1;
    }
    Err(internal(
        "function registry record missing expected argument role",
    ))
}

/// Domain condition $u \ne 0$.
fn nonzero_domain(u: &Term, context: &mut Context) -> Result<Term> {
    if is_exact_nonzero(u) {
        Term::truth(true, context)
    } else if is_exact_zero(u) {
        Term::truth(false, context)
    } else {
        let zero = Term::number(Rational::from(0_i64), context)?;
        Term::comparison(Relation::Ne, u, &zero, context)
    }
}

/// Domain condition for real unit interval $[-1, 1]$ (`asin`, `acos`).
fn real_unit_interval_domain(u: &Term, context: &mut Context) -> Result<Term> {
    if let Some(q) = u.as_number() {
        let minus_one = Rational::from(-1_i64);
        let one = Rational::from(1_i64);
        let ge_low = q.compare(&minus_one, context)? != Ordering::Less;
        let le_high = q.compare(&one, context)? != Ordering::Greater;
        return Term::truth(ge_low && le_high, context);
    }
    if is_exact_nonreal(u) {
        return Term::truth(false, context);
    }
    if let Some(q) = pi_multiple(u) {
        let abs_q = if q.is_negative() {
            q.negate(context)?
        } else {
            q
        };
        let one_third = Rational::new(Integer::from(1_i64), Integer::from(3_i64), context)?;
        if abs_q.compare(&one_third, context)? != Ordering::Less {
            return Term::truth(false, context);
        }
        let one_quarter = Rational::new(Integer::from(1_i64), Integer::from(4_i64), context)?;
        if abs_q.compare(&one_quarter, context)? != Ordering::Greater {
            return Term::truth(true, context);
        }
        let minus_one = Term::number(Rational::from(-1_i64), context)?;
        let one = Term::number(Rational::from(1_i64), context)?;
        let ge = Term::comparison(Relation::Ge, u, &minus_one, context)?;
        let le = Term::comparison(Relation::Le, u, &one, context)?;
        return Term::and(&[ge, le], context);
    }
    let is_real = Term::property("real", u, context)?;
    let minus_one = Term::number(Rational::from(-1_i64), context)?;
    let one = Term::number(Rational::from(1_i64), context)?;
    let ge = Term::comparison(Relation::Ge, u, &minus_one, context)?;
    let le = Term::comparison(Relation::Le, u, &one, context)?;
    Term::and(&[is_real, ge, le], context)
}

/// Domain condition for positive integer degree $n$ (`rootn`).
fn positive_degree_domain(n: &Term, context: &mut Context) -> Result<Term> {
    if let Some(q) = n.as_number() {
        return Term::truth(q.is_integer() && q.is_positive(), context);
    }
    if n.kind() == TermKind::Constant || is_exact_zero(n) {
        return Term::truth(false, context);
    }
    let is_int = Term::property("integer", n, context)?;
    let one = Term::number(Rational::from(1_i64), context)?;
    let ge_one = Term::comparison(Relation::Ge, n, &one, context)?;
    Term::and(&[is_int, ge_one], context)
}

/// Whether `u` is an exact zero literal or a zero witness `0 * ...`.
fn is_exact_zero(u: &Term) -> bool {
    if let Some(q) = u.as_number() {
        return q.is_zero();
    }
    if let Some((coeff, _)) = u.as_product() {
        return coeff.is_zero();
    }
    false
}

/// Whether `u` is an exact nonzero literal (`q != 0`, any rank-1 constant
/// `pi`, `i`, or real algebraic constant `c`, or a nonzero rational multiple
/// `q*c`).
fn is_exact_nonzero(u: &Term) -> bool {
    if let Some(q) = u.as_number() {
        return !q.is_zero();
    }
    if u.kind() == TermKind::Constant {
        return true;
    }
    if let Some((coeff, factors)) = u.as_product() {
        return !coeff.is_zero() && factors.len() == 1 && factors[0].kind() == TermKind::Constant;
    }
    false
}

/// Whether `u` is an exact real literal (`q`, `pi`, a real algebraic constant
/// `c`, or a nonzero rational multiple thereof).
fn is_exact_real(u: &Term) -> bool {
    if u.as_number().is_some() {
        return true;
    }
    if u.as_constant() == Some("pi") || u.as_real_algebraic().is_some() {
        return true;
    }
    if let Some((coeff, factors)) = u.as_product() {
        return !coeff.is_zero()
            && factors.len() == 1
            && (factors[0].as_constant() == Some("pi")
                || factors[0].as_real_algebraic().is_some());
    }
    false
}

/// Whether `u` is an exact non-real literal (`i`, a canonical complex algebraic
/// constant `c`, or a nonzero rational multiple `q*i` / `q*c`).
fn is_exact_nonreal(u: &Term) -> bool {
    if u.as_constant() == Some("i") || u.as_complex_algebraic().is_some() {
        return true;
    }
    if let Some((coeff, factors)) = u.as_product() {
        return !coeff.is_zero()
            && factors.len() == 1
            && (factors[0].as_constant() == Some("i")
                || factors[0].as_complex_algebraic().is_some());
    }
    false
}

/// Extracts the exact rational multiplier `q` when `u` is `pi` or `q * pi`
/// (with `q != 0`).
fn pi_multiple(u: &Term) -> Option<Rational> {
    if u.as_constant() == Some("pi") {
        return Some(Rational::from(1_i64));
    }
    if let Some((coeff, factors)) = u.as_product()
        && !coeff.is_zero()
        && factors.len() == 1
        && factors[0].as_constant() == Some("pi")
    {
        return Some(coeff.clone());
    }
    None
}

/// Constructs a `FaultKind::Internal` error with no span.
pub(super) fn internal(message: &'static str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}
