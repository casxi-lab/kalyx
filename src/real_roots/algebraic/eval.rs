//! Exact evaluation of polynomials, rational functions, and ground algebraic
//! terms at [`RealAlgebraic`] points.
//!
//! All traversals are strictly iterative using explicit heap stacks, preserve
//! retained [`RationalFunction`] domain conditions (rejecting both poles and
//! removable holes with `Fault(OutsideDomain)`), and restore temporary context
//! storage on both success and failure.

use std::cmp::Ordering;

use crate::algebra::{RationalFunction, subresultant_resultant};
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::{Term, TermKind};
use crate::{Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result};

use super::super::DEGREE_WIDTH;
use super::super::check_polynomial_without_ring;
use super::super::sturm::{Sturm, internal};
use super::arithmetic::{newton_interpolate, sample_point, squarefree_part};
use super::{
    RealAlgebraic, RealAlgebraicRepr, bisect_irreducible, canonicalize_from_poly_and_interval,
    rebuild_in_ring,
};

/// Evaluates a univariate polynomial $p \in \mathbb{Q}[x]$ at an exact real
/// algebraic point $\alpha$.
///
/// For irrational $\alpha$ with minimal polynomial $m$ of degree $d \ge 2$,
/// reduces $p \bmod m$ first so $p(\alpha) = 0 \iff m \mid p$ decides without
/// resultants, and evaluates nonzero remainders $r$ ($1 \le \deg r < d$) via
/// the degree-$d$ characteristic resultant $\mathrm{Res}_y(m(y), x - r(y))$.
///
/// # Errors
///
/// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
/// `Fault(Internal)` if an internal invariant fails.
pub fn evaluate_polynomial(
    polynomial: &Polynomial<Rationals>,
    point: &RealAlgebraic,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let mark = context.mark();
    let result = evaluate_polynomial_inner(polynomial, point, context);
    context.restore(mark);
    result
}

fn evaluate_polynomial_inner(
    polynomial: &Polynomial<Rationals>,
    point: &RealAlgebraic,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    check_polynomial_without_ring(polynomial, context)?;
    point.check(context)?;

    if polynomial.is_zero() {
        return RealAlgebraic::from_rational(&Rational::from(0_i64), context);
    }

    match &point.repr {
        RealAlgebraicRepr::Rational(q) => {
            let ring = PolynomialRing::new(Rationals, "x", context)?;
            let val = ring.evaluate(polynomial, q, context)?;
            RealAlgebraic::from_rational(&val, context)
        }
        RealAlgebraicRepr::Irrational {
            minpoly,
            interval: (l, u),
            ..
        } => {
            let ring_y = PolynomialRing::new(Rationals, "y", context)?;
            let p_y = rebuild_in_ring(&ring_y, polynomial, context)?;
            let m_y = rebuild_in_ring(&ring_y, minpoly, context)?;
            let rem = ring_y.remainder(&p_y, &m_y, context)?;

            match rem.degree() {
                None => RealAlgebraic::from_rational(&Rational::from(0_i64), context),
                Some(0) => {
                    let c = rem
                        .coefficients()
                        .first()
                        .ok_or_else(|| internal("degree-0 polynomial has no constant term"))?;
                    RealAlgebraic::from_rational(c, context)
                }
                Some(_) => evaluate_reduced_poly_at_irrational(&ring_y, &m_y, l, u, &rem, context),
            }
        }
    }
}

/// Evaluates a nonzero polynomial `rem` ($1 \le \deg \mathrm{rem} < \deg m$) at
/// an irrational root $\alpha \in (l, u)$ of monic irreducible $m$ via the
/// degree-$\deg m$ characteristic resultant $\mathrm{Res}_y(m(y), x - \mathrm{rem}(y))$.
fn evaluate_reduced_poly_at_irrational(
    ring_y: &PolynomialRing<Rationals>,
    minpoly_y: &Polynomial<Rationals>,
    lower: &Rational,
    upper: &Rational,
    rem: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let Some(d) = minpoly_y.degree() else {
        return Err(internal("irrational algebraic number has zero minpoly"));
    };
    let n = usize::try_from(d).map_err(|_| internal("polynomial degree exceeds usize"))?;
    let neg_rem = ring_y.negate(rem, context)?;

    let sample_count = u64::try_from(n + 1).map_err(|_| internal("sample count exceeds u64"))?;
    context.check_storage(Storage::new(sample_count, 0), LimitScope::Temporary)?;
    let mut xs = Vec::with_capacity(n + 1);
    let mut ys = Vec::with_capacity(n + 1);
    let mut sample_storage = Storage::ZERO;
    let mut k = 0_usize;
    while k <= n {
        context.charge(1)?;
        let x0 = sample_point(k);
        let x0_poly = ring_y.constant(&x0, context)?;
        let slice = ring_y.add(&x0_poly, &neg_rem, context)?;
        let val = subresultant_resultant(ring_y, minpoly_y, &slice, context)?;
        sample_storage = sample_storage
            .saturating_add(x0.storage())
            .saturating_add(val.storage());
        context.check_storage(sample_storage, LimitScope::Temporary)?;
        xs.push(x0);
        ys.push(val);
        k += 1;
    }

    let ring_x = PolynomialRing::new(Rationals, "x", context)?;
    let char_poly = newton_interpolate(&ring_x, &xs, &ys, context)?;
    if char_poly.degree() != Some(d) {
        return Err(internal(
            "characteristic resultant polynomial did not attain expected degree",
        ));
    }
    let sqf = squarefree_part(&ring_x, &char_poly, context)?;
    let sturm = Sturm::new(&sqf, context)?;

    let mut al = lower.clone();
    let mut au = upper.clone();
    let mut left_sign: Option<Ordering> = None;

    let (val_l, val_u) = loop {
        context.charge(1)?;
        let (lo, hi) = eval_poly_interval(rem, &al, &au, context)?;
        if lo.compare(&hi, context)? == Ordering::Less {
            let low_zero = sturm.evaluate_base_sign(&lo, context)? == Ordering::Equal;
            let high_zero = sturm.evaluate_base_sign(&hi, context)? == Ordering::Equal;
            if !low_zero && !high_zero {
                let count = sturm.closed_count(Some(&lo), Some(&hi), context)?;
                if count == 0 {
                    return Err(internal(
                        "polynomial evaluation interval contains no root of characteristic polynomial",
                    ));
                }
                if count == 1 {
                    break (lo, hi);
                }
            }
        }
        left_sign = Some(bisect_irreducible(
            minpoly_y, &mut al, &mut au, left_sign, context,
        )?);
        let temp = al.storage().saturating_add(au.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    };

    canonicalize_from_poly_and_interval(&ring_x, &sqf, &val_l, &val_u, context)
}

/// Evaluates `poly` over the closed rational interval `[lo, hi]` using exact
/// rational interval arithmetic (Horner scheme), returning a sound enclosure
/// `[out_lo, out_hi]` containing `poly(t)` for every $t \in [\mathrm{lo}, \mathrm{hi}]$.
fn eval_poly_interval(
    poly: &Polynomial<Rationals>,
    lo: &Rational,
    hi: &Rational,
    context: &mut Context,
) -> Result<(Rational, Rational)> {
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    let Some(&top_deg) = degrees.last() else {
        let zero = Rational::from(0_i64);
        return Ok((zero.clone(), zero));
    };
    let top_c = coeffs[coeffs.len() - 1].clone();
    let mut cur_lo = top_c.clone();
    let mut cur_hi = top_c;
    let mut prev_deg = top_deg;
    let mut idx = coeffs.len() - 1;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let deg = degrees[idx];
        let gap = prev_deg - deg;
        let (pow_lo, pow_hi) = interval_power(lo, hi, gap, context)?;
        let (mul_lo, mul_hi) = interval_mul(&cur_lo, &cur_hi, &pow_lo, &pow_hi, context)?;
        cur_lo = mul_lo.add(&coeffs[idx], context)?;
        cur_hi = mul_hi.add(&coeffs[idx], context)?;
        prev_deg = deg;
    }
    if prev_deg > 0 {
        let (pow_lo, pow_hi) = interval_power(lo, hi, prev_deg, context)?;
        let (mul_lo, mul_hi) = interval_mul(&cur_lo, &cur_hi, &pow_lo, &pow_hi, context)?;
        cur_lo = mul_lo;
        cur_hi = mul_hi;
    }
    Ok((cur_lo, cur_hi))
}

/// Exact interval power $[a, b]^n$ for $n \ge 1$.
pub(in crate::real_roots) fn interval_power(
    lo: &Rational,
    hi: &Rational,
    exp: u64,
    context: &mut Context,
) -> Result<(Rational, Rational)> {
    let exp_i64 = i64::try_from(exp).map_err(|_| internal("polynomial degree exceeds i64::MAX"))?;
    let p_lo = lo.power(exp_i64, context)?;
    let p_hi = hi.power(exp_i64, context)?;
    if exp & 1 == 1 {
        return Ok((p_lo, p_hi));
    }
    if !lo.is_negative() {
        return Ok((p_lo, p_hi));
    }
    if !hi.is_positive() {
        return Ok((p_hi, p_lo));
    }
    let max_val = if p_lo.compare(&p_hi, context)? == Ordering::Greater {
        p_lo
    } else {
        p_hi
    };
    Ok((Rational::from(0_i64), max_val))
}

/// Exact interval product $[a, b] \cdot [c, d]$.
pub(in crate::real_roots) fn interval_mul(
    a: &Rational,
    b: &Rational,
    c: &Rational,
    d: &Rational,
    context: &mut Context,
) -> Result<(Rational, Rational)> {
    let corners = [
        a.multiply(c, context)?,
        a.multiply(d, context)?,
        b.multiply(c, context)?,
        b.multiply(d, context)?,
    ];
    let mut min_v = corners[0].clone();
    let mut max_v = corners[0].clone();
    let mut i = 1_usize;
    while i < corners.len() {
        if corners[i].compare(&min_v, context)? == Ordering::Less {
            min_v = corners[i].clone();
        }
        if corners[i].compare(&max_v, context)? == Ordering::Greater {
            max_v = corners[i].clone();
        }
        i += 1;
    }
    Ok((min_v, max_v))
}

/// Evaluates a univariate [`RationalFunction`] at an exact [`RealAlgebraic`]
/// point, checking every preserved domain condition first.
///
/// Rejects both poles and removable holes (any condition vanishing at `point`)
/// with `Fault(OutsideDomain)`, and rejects a zero denominator with
/// `Fault(DivisionByZero)`.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `point` is a root of any preserved
/// domain condition, `Fault(DivisionByZero)` when a stored denominator or
/// condition is identically zero or evaluates to zero, `ResourceLimit`,
/// `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)`.
pub fn evaluate_rational_function(
    function: &RationalFunction,
    point: &RealAlgebraic,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let mark = context.mark();
    let result = evaluate_rational_function_inner(function, point, context);
    context.restore(mark);
    result
}

fn evaluate_rational_function_inner(
    function: &RationalFunction,
    point: &RealAlgebraic,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    context.charge(1)?;
    point.check(context)?;

    if function.denominator().is_zero() {
        return Err(Error::new(
            FaultKind::DivisionByZero,
            None,
            "rational function denominator is zero",
        ));
    }
    check_polynomial_without_ring(function.numerator(), context)?;
    check_polynomial_without_ring(function.denominator(), context)?;
    for cond in function.conditions() {
        if cond.is_zero() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "rational function condition is zero",
            ));
        }
        check_polynomial_without_ring(cond, context)?;
    }

    for cond in function.conditions() {
        let cond_val = evaluate_polynomial_inner(cond, point, context)?;
        if cond_val.is_zero() == Evidence::Proved {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "rational function is undefined at an excluded domain point",
            ));
        }
    }

    let den_val = evaluate_polynomial_inner(function.denominator(), point, context)?;
    if den_val.is_zero() == Evidence::Proved {
        return Err(Error::new(
            FaultKind::DivisionByZero,
            None,
            "rational function denominator vanishes at evaluation point",
        ));
    }
    let num_val = evaluate_polynomial_inner(function.numerator(), point, context)?;
    num_val.divide(&den_val, context)
}

/// Explicit frame for iterative evaluation of a ground algebraic [`Term`].
enum EvalFrame<'a> {
    Enter(&'a Term),
    Power(i64),
    Product {
        coeff: &'a Rational,
        count: usize,
    },
    Sum {
        constant: &'a Rational,
        coeffs: &'a [Rational],
    },
    Sqrt,
    RootN,
}

/// Evaluates a ground canonical [`Term`] built from exact rationals, rank-1
/// real algebraic constants, sums, products, integer powers, `sqrt`, and
/// `rootn` into a canonical [`RealAlgebraic`] value using an explicit heap
/// stack (no native recursion).
///
/// Zero-coefficient product and sum witnesses (such as $0 \cdot b^{-1}$ or
/// $b^{-1} - b^{-1}$) are evaluated strictly so hidden divisions by zero or
/// domain faults are never silently discarded.
///
/// # Errors
///
/// Returns `Fault(UnknownSymbol)` if `term` contains a free symbol,
/// `Fault(OutsideDomain)` for unsupported calls, non-algebraic constants,
/// conditions, or out-of-domain radicals, `Fault(DivisionByZero)` for division
/// by zero or negative powers of zero, `ResourceLimit`, `Cancelled`,
/// `DeadlineExceeded`, or `Fault(Internal)`.
pub fn evaluate_algebraic_term(term: &Term, context: &mut Context) -> Result<RealAlgebraic> {
    let mark = context.mark();
    let result = evaluate_algebraic_term_inner(term, context);
    context.restore(mark);
    result
}

fn evaluate_algebraic_term_inner(term: &Term, context: &mut Context) -> Result<RealAlgebraic> {
    context.check(LimitField::Depth, term.depth())?;

    let mut work: Vec<EvalFrame<'_>> = vec![EvalFrame::Enter(term)];
    let mut values: Vec<RealAlgebraic> = Vec::new();

    while let Some(frame) = work.pop() {
        context.charge(1)?;
        match frame {
            EvalFrame::Enter(node) => match node.kind() {
                TermKind::Number => {
                    let q = node
                        .as_number()
                        .ok_or_else(|| internal("number term missing rational value"))?;
                    values.push(RealAlgebraic::from_rational(q, context)?);
                }
                TermKind::Symbol => {
                    return Err(Error::new(
                        FaultKind::UnknownSymbol,
                        None,
                        "algebraic expression contains an unbound symbol",
                    ));
                }
                TermKind::Constant => {
                    if let Some((coeffs, index)) = node.as_real_algebraic() {
                        let alg = real_algebraic_from_dense_id(coeffs, index, context)?;
                        values.push(alg);
                    } else {
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "constant is not a real algebraic number",
                        ));
                    }
                }
                TermKind::Condition => {
                    return Err(Error::new(
                        FaultKind::OutsideDomain,
                        None,
                        "condition is not a real algebraic number",
                    ));
                }
                TermKind::Power => {
                    let (base, exponent) = node
                        .as_power()
                        .ok_or_else(|| internal("power term missing base or exponent"))?;
                    work.push(EvalFrame::Power(exponent));
                    work.push(EvalFrame::Enter(base));
                }
                TermKind::Product => {
                    let (coeff, factors) = node
                        .as_product()
                        .ok_or_else(|| internal("product term missing factors"))?;
                    work.push(EvalFrame::Product {
                        coeff,
                        count: factors.len(),
                    });
                    for factor in factors.iter().rev() {
                        work.push(EvalFrame::Enter(factor));
                    }
                }
                TermKind::Sum => {
                    let (constant, coeffs, cores) = node
                        .as_sum()
                        .ok_or_else(|| internal("sum term missing summands"))?;
                    if coeffs.len() != cores.len() {
                        return Err(internal("sum term coefficients and cores length mismatch"));
                    }
                    work.push(EvalFrame::Sum { constant, coeffs });
                    for core in cores.iter().rev() {
                        work.push(EvalFrame::Enter(core));
                    }
                }
                TermKind::Call => {
                    let name = node
                        .as_call()
                        .ok_or_else(|| internal("call term missing head name"))?;
                    let args = node.children();
                    match (name, args.len()) {
                        ("sqrt", 1) => {
                            work.push(EvalFrame::Sqrt);
                            work.push(EvalFrame::Enter(&args[0]));
                        }
                        ("rootn", 2) => {
                            work.push(EvalFrame::RootN);
                            work.push(EvalFrame::Enter(&args[1]));
                            work.push(EvalFrame::Enter(&args[0]));
                        }
                        _ => {
                            return Err(Error::new(
                                FaultKind::OutsideDomain,
                                None,
                                "unsupported call in real algebraic expression",
                            ));
                        }
                    }
                }
            },
            EvalFrame::Power(exponent) => {
                let base = values
                    .pop()
                    .ok_or_else(|| internal("evaluation stack underflow on power"))?;
                values.push(base.power(exponent, context)?);
            }
            EvalFrame::Product { coeff, count } => {
                if values.len() < count {
                    return Err(internal("evaluation stack underflow on product"));
                }
                let start = values.len() - count;
                let mut acc = RealAlgebraic::from_rational(coeff, context)?;
                let mut idx = start;
                while idx < values.len() {
                    acc = acc.multiply(&values[idx], context)?;
                    idx += 1;
                }
                values.truncate(start);
                values.push(acc);
            }
            EvalFrame::Sum { constant, coeffs } => {
                let count = coeffs.len();
                if values.len() < count {
                    return Err(internal("evaluation stack underflow on sum"));
                }
                let start = values.len() - count;
                let mut acc = RealAlgebraic::from_rational(constant, context)?;
                let mut idx = 0_usize;
                while idx < count {
                    let scale = RealAlgebraic::from_rational(&coeffs[idx], context)?;
                    let term_val = scale.multiply(&values[start + idx], context)?;
                    acc = acc.add(&term_val, context)?;
                    idx += 1;
                }
                values.truncate(start);
                values.push(acc);
            }
            EvalFrame::Sqrt => {
                let arg = values
                    .pop()
                    .ok_or_else(|| internal("evaluation stack underflow on sqrt"))?;
                values.push(arg.nth_root(2, context)?);
            }
            EvalFrame::RootN => {
                let deg_val = values
                    .pop()
                    .ok_or_else(|| internal("evaluation stack underflow on rootn degree"))?;
                let radicand = values
                    .pop()
                    .ok_or_else(|| internal("evaluation stack underflow on rootn radicand"))?;
                let Some(deg_rat) = deg_val.as_rational() else {
                    return Err(Error::new(
                        FaultKind::OutsideDomain,
                        None,
                        "rootn degree must be a positive integer",
                    ));
                };
                if !deg_rat.is_integer() || !deg_rat.is_positive() {
                    return Err(Error::new(
                        FaultKind::OutsideDomain,
                        None,
                        "rootn degree must be a positive integer",
                    ));
                }
                let deg_u64 = deg_rat.numerator().magnitude_u64();
                context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, deg_u64, None)?;
                let degree = deg_u64.ok_or_else(|| internal("checked degree did not fit u64"))?;
                values.push(radicand.nth_root(degree, context)?);
            }
        }
        let mut temp = Storage::ZERO;
        for v in &values {
            temp = temp.saturating_add(v.storage());
        }
        context.check_storage(temp, LimitScope::Temporary)?;
    }

    if values.len() != 1 {
        return Err(internal(
            "algebraic term evaluation left unexpected stack depth",
        ));
    }
    values
        .pop()
        .ok_or_else(|| internal("algebraic term evaluation produced no value"))
}

/// Reconstructs a canonical [`RealAlgebraic`] from a rank-1 real algebraic
/// constant's dense ascending-degree minimal polynomial coefficients and
/// 0-based ascending real-root index.
fn real_algebraic_from_dense_id(
    coeffs: &[Rational],
    index: u64,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let x = ring.generator(context)?;
    let mut poly = ring.zero(context)?;
    for coeff in coeffs.iter().rev() {
        context.charge(1)?;
        let prod = ring.multiply(&poly, &x, context)?;
        let c = ring.constant(coeff, context)?;
        poly = ring.add(&prod, &c, context)?;
    }
    RealAlgebraic::from_root(&poly, index, context)
}
