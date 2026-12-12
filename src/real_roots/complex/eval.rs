//! Exact evaluation of polynomials, rational functions, and ground algebraic
//! terms at [`ComplexAlgebraic`] points.
//!
//! All traversals are strictly iterative using explicit heap stacks (no native
//! recursion), preserve retained [`RationalFunction`] domain conditions
//! (rejecting both poles and removable holes with `Fault(OutsideDomain)`), and
//! restore temporary context storage on both success and failure.

use crate::algebra::{RationalFunction, subresultant_resultant};
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::{Term, TermKind};
use crate::{Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result};

use super::super::DEGREE_WIDTH;
use super::super::algebraic::arithmetic::{newton_interpolate, sample_point, squarefree_part};
use super::super::algebraic::eval::evaluate_polynomial;
use super::super::algebraic::{RealAlgebraic, rebuild_in_ring};
use super::super::check_polynomial_without_ring;
use super::super::sturm::{internal, to_primitive_integer_poly};
use super::arithmetic::{
    box_is_nondegenerate, canonicalize_from_sqf_and_box, complex_box_add, complex_box_mul,
    complex_box_power,
};
use super::isolate::{WindingOutcome, rect_winding_number, refine_rect_both};
use super::{ComplexAlgebraic, ComplexAlgebraicRepr, ComplexRect};

/// Evaluates a univariate polynomial $p \in \mathbb{Q}[x]$ at an exact complex
/// algebraic point $z$.
///
/// For real $z$, delegates to [`evaluate_polynomial`]. For non-real $z$ with
/// minimal polynomial $m$ of degree $d \ge 2$, reduces $p \bmod m$ first so
/// $p(z) = 0 \iff m \mid p$ decides without resultants, and evaluates nonzero
/// positive-degree remainders $r$ via the degree-$d$ characteristic resultant
/// $\mathrm{Res}_y(m(y), x - r(y))$ and exact complex interval Horner
/// enclosure.
///
/// # Errors
///
/// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
/// `Fault(Internal)` if an internal invariant fails.
pub fn evaluate_complex_polynomial(
    polynomial: &Polynomial<Rationals>,
    point: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let mark = context.mark();
    let result = evaluate_complex_polynomial_inner(polynomial, point, context);
    context.restore(mark);
    result
}

fn evaluate_complex_polynomial_inner(
    polynomial: &Polynomial<Rationals>,
    point: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    check_polynomial_without_ring(polynomial, context)?;
    point.check(context)?;

    if polynomial.is_zero() {
        return ComplexAlgebraic::from_rational(&Rational::from(0_i64), context);
    }

    match &point.repr {
        ComplexAlgebraicRepr::Real(r) => {
            let val = evaluate_polynomial(polynomial, r, context)?;
            ComplexAlgebraic::from_real_inner(&val, context)
        }
        ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
            let ring_y = PolynomialRing::new(Rationals, "y", context)?;
            let p_y = rebuild_in_ring(&ring_y, polynomial, context)?;
            let m_y = rebuild_in_ring(&ring_y, minpoly, context)?;
            let rem = ring_y.remainder(&p_y, &m_y, context)?;

            match rem.degree() {
                None => ComplexAlgebraic::from_rational(&Rational::from(0_i64), context),
                Some(0) => {
                    let c = rem
                        .coefficients()
                        .first()
                        .ok_or_else(|| internal("degree-0 polynomial has no constant term"))?;
                    ComplexAlgebraic::from_rational(c, context)
                }
                Some(_) => evaluate_reduced_poly_at_nonreal(&ring_y, &m_y, rect, &rem, context),
            }
        }
    }
}

/// Evaluates a nonzero polynomial `rem` ($1 \le \deg \mathrm{rem} < \deg m$) at
/// a non-real root $z$ of monic irreducible $m$ isolated in `rect`, via the
/// degree-$\deg m$ characteristic resultant $\mathrm{Res}_y(m(y), x - \mathrm{rem}(y))$.
pub(super) fn evaluate_reduced_poly_at_nonreal(
    ring_y: &PolynomialRing<Rationals>,
    minpoly_y: &Polynomial<Rationals>,
    rect: &ComplexRect,
    rem: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let Some(d) = minpoly_y.degree() else {
        return Err(internal("non-real algebraic number has zero minpoly"));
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
    let prim_sqf = to_primitive_integer_poly(&sqf, context)?;
    let prim_m = to_primitive_integer_poly(minpoly_y, context)?;

    let mut loc = rect.clone();
    let val_box = loop {
        context.charge(1)?;
        let out_box = eval_poly_complex_box(rem, &loc, context)?;
        if box_is_nondegenerate(&out_box, context)? {
            match rect_winding_number(&prim_sqf, &out_box, context)? {
                WindingOutcome::Count(0) => {
                    return Err(internal(
                        "complex polynomial evaluation box contains no root of characteristic polynomial",
                    ));
                }
                WindingOutcome::Count(1) => break out_box,
                WindingOutcome::Count(_) | WindingOutcome::RootOnBoundary => {}
            }
        }
        refine_rect_both(&prim_m, &mut loc, context)?;
        context.check_storage(loc.storage(), LimitScope::Temporary)?;
    };

    canonicalize_from_sqf_and_box(&ring_x, &sqf, &val_box, context)
}

/// Evaluates `poly` over the closed complex box `rect` using exact iterative
/// complex interval Horner evaluation.
fn eval_poly_complex_box(
    poly: &Polynomial<Rationals>,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<ComplexRect> {
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    let zero = Rational::from(0_i64);
    let Some(&top_deg) = degrees.last() else {
        return Ok(ComplexRect {
            re_lo: zero.clone(),
            re_hi: zero.clone(),
            im_lo: zero.clone(),
            im_hi: zero,
        });
    };
    let top_c = coeffs[coeffs.len() - 1].clone();
    let mut acc = ComplexRect {
        re_lo: top_c.clone(),
        re_hi: top_c,
        im_lo: zero.clone(),
        im_hi: zero.clone(),
    };
    let mut prev_deg = top_deg;
    let mut idx = coeffs.len() - 1;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let deg = degrees[idx];
        let gap = prev_deg - deg;
        let pow_box = complex_box_power(rect, gap, context)?;
        let prod = complex_box_mul(&acc, &pow_box, context)?;
        let c_box = ComplexRect {
            re_lo: coeffs[idx].clone(),
            re_hi: coeffs[idx].clone(),
            im_lo: zero.clone(),
            im_hi: zero.clone(),
        };
        acc = complex_box_add(&prod, &c_box, context)?;
        prev_deg = deg;
    }
    if prev_deg > 0 {
        let pow_box = complex_box_power(rect, prev_deg, context)?;
        acc = complex_box_mul(&acc, &pow_box, context)?;
    }
    Ok(acc)
}

/// Evaluates a univariate [`RationalFunction`] at an exact [`ComplexAlgebraic`]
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
pub fn evaluate_complex_rational_function(
    function: &RationalFunction,
    point: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let mark = context.mark();
    let result = evaluate_complex_rational_function_inner(function, point, context);
    context.restore(mark);
    result
}

fn evaluate_complex_rational_function_inner(
    function: &RationalFunction,
    point: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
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
        let cond_val = evaluate_complex_polynomial_inner(cond, point, context)?;
        if cond_val.is_zero() == Evidence::Proved {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "rational function is undefined at an excluded domain point",
            ));
        }
    }

    let den_val = evaluate_complex_polynomial_inner(function.denominator(), point, context)?;
    if den_val.is_zero() == Evidence::Proved {
        return Err(Error::new(
            FaultKind::DivisionByZero,
            None,
            "rational function denominator vanishes at evaluation point",
        ));
    }
    let num_val = evaluate_complex_polynomial_inner(function.numerator(), point, context)?;
    num_val.divide(&den_val, context)
}

/// Explicit frame for iterative evaluation of a ground complex algebraic [`Term`].
enum ComplexEvalFrame<'a> {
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

/// Evaluates a ground canonical [`Term`] built from exact rationals, `i`,
/// rank-1 algebraic constants, sums, products, integer powers, `sqrt`, and
/// `rootn` (principal roots) into a canonical [`ComplexAlgebraic`] value using
/// an explicit heap stack (no native recursion).
///
/// Zero-coefficient product and sum witnesses (such as $0 \cdot b^{-1}$ or
/// $b^{-1} - b^{-1}$) are evaluated strictly so hidden divisions by zero or
/// domain faults are never silently discarded.
///
/// # Errors
///
/// Returns `Fault(UnknownSymbol)` if `term` contains a free symbol,
/// `Fault(OutsideDomain)` for unsupported calls, non-algebraic constants (such
/// as `pi`), conditions, or out-of-domain radical degrees,
/// `Fault(DivisionByZero)` for division by zero or negative powers of zero,
/// `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)`.
pub fn evaluate_complex_term(term: &Term, context: &mut Context) -> Result<ComplexAlgebraic> {
    let mark = context.mark();
    let result = evaluate_complex_term_inner(term, context);
    context.restore(mark);
    result
}

fn evaluate_complex_term_inner(term: &Term, context: &mut Context) -> Result<ComplexAlgebraic> {
    context.check(LimitField::Depth, term.depth())?;

    let mut work: Vec<ComplexEvalFrame<'_>> = vec![ComplexEvalFrame::Enter(term)];
    let mut values: Vec<ComplexAlgebraic> = Vec::new();

    while let Some(frame) = work.pop() {
        context.charge(1)?;
        match frame {
            ComplexEvalFrame::Enter(node) => match node.kind() {
                TermKind::Number => {
                    let q = node
                        .as_number()
                        .ok_or_else(|| internal("number term missing rational value"))?;
                    values.push(ComplexAlgebraic::from_rational(q, context)?);
                }
                TermKind::Symbol => {
                    return Err(Error::new(
                        FaultKind::UnknownSymbol,
                        None,
                        "complex algebraic expression contains an unbound symbol",
                    ));
                }
                TermKind::Constant => {
                    if node.as_constant() == Some("i") {
                        values.push(imaginary_unit(context)?);
                    } else if let Some((coeffs, index)) = node.as_real_algebraic() {
                        let alg = real_algebraic_from_dense_id(coeffs, index, context)?;
                        values.push(ComplexAlgebraic::from_real_inner(&alg, context)?);
                    } else if let Some((coeffs, index)) = node.as_complex_algebraic() {
                        let alg = complex_algebraic_from_dense_id(coeffs, index, context)?;
                        values.push(alg);
                    } else {
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "constant is not a complex algebraic number",
                        ));
                    }
                }
                TermKind::Condition => {
                    return Err(Error::new(
                        FaultKind::OutsideDomain,
                        None,
                        "condition is not a complex algebraic number",
                    ));
                }
                TermKind::Power => {
                    let (base, exponent) = node
                        .as_power()
                        .ok_or_else(|| internal("power term missing base or exponent"))?;
                    work.push(ComplexEvalFrame::Power(exponent));
                    work.push(ComplexEvalFrame::Enter(base));
                }
                TermKind::Product => {
                    let (coeff, factors) = node
                        .as_product()
                        .ok_or_else(|| internal("product term missing factors"))?;
                    work.push(ComplexEvalFrame::Product {
                        coeff,
                        count: factors.len(),
                    });
                    for factor in factors.iter().rev() {
                        work.push(ComplexEvalFrame::Enter(factor));
                    }
                }
                TermKind::Sum => {
                    let (constant, coeffs, cores) = node
                        .as_sum()
                        .ok_or_else(|| internal("sum term missing summands"))?;
                    if coeffs.len() != cores.len() {
                        return Err(internal("sum term coefficients and cores length mismatch"));
                    }
                    work.push(ComplexEvalFrame::Sum { constant, coeffs });
                    for core in cores.iter().rev() {
                        work.push(ComplexEvalFrame::Enter(core));
                    }
                }
                TermKind::Call => {
                    let name = node
                        .as_call()
                        .ok_or_else(|| internal("call term missing head name"))?;
                    let args = node.children();
                    match (name, args.len()) {
                        ("sqrt", 1) => {
                            work.push(ComplexEvalFrame::Sqrt);
                            work.push(ComplexEvalFrame::Enter(&args[0]));
                        }
                        ("rootn", 2) => {
                            work.push(ComplexEvalFrame::RootN);
                            work.push(ComplexEvalFrame::Enter(&args[1]));
                            work.push(ComplexEvalFrame::Enter(&args[0]));
                        }
                        _ => {
                            return Err(Error::new(
                                FaultKind::OutsideDomain,
                                None,
                                "unsupported call in complex algebraic expression",
                            ));
                        }
                    }
                }
            },
            ComplexEvalFrame::Power(exponent) => {
                let base = values
                    .pop()
                    .ok_or_else(|| internal("evaluation stack underflow on power"))?;
                values.push(base.power(exponent, context)?);
            }
            ComplexEvalFrame::Product { coeff, count } => {
                if values.len() < count {
                    return Err(internal("evaluation stack underflow on product"));
                }
                let start = values.len() - count;
                let mut acc = ComplexAlgebraic::from_rational(coeff, context)?;
                let mut idx = start;
                while idx < values.len() {
                    acc = acc.multiply(&values[idx], context)?;
                    idx += 1;
                }
                values.truncate(start);
                values.push(acc);
            }
            ComplexEvalFrame::Sum { constant, coeffs } => {
                let count = coeffs.len();
                if values.len() < count {
                    return Err(internal("evaluation stack underflow on sum"));
                }
                let start = values.len() - count;
                let mut acc = ComplexAlgebraic::from_rational(constant, context)?;
                let mut idx = 0_usize;
                while idx < count {
                    let scale = ComplexAlgebraic::from_rational(&coeffs[idx], context)?;
                    let term_val = scale.multiply(&values[start + idx], context)?;
                    acc = acc.add(&term_val, context)?;
                    idx += 1;
                }
                values.truncate(start);
                values.push(acc);
            }
            ComplexEvalFrame::Sqrt => {
                let arg = values
                    .pop()
                    .ok_or_else(|| internal("evaluation stack underflow on sqrt"))?;
                values.push(arg.principal_root(2, context)?);
            }
            ComplexEvalFrame::RootN => {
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
                values.push(radicand.principal_root(degree, context)?);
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
            "complex algebraic term evaluation left unexpected stack depth",
        ));
    }
    values
        .pop()
        .ok_or_else(|| internal("complex algebraic term evaluation produced no value"))
}

/// Builds the canonical imaginary unit $i$ as `from_root(x^2 + 1, 1)`.
fn imaginary_unit(context: &mut Context) -> Result<ComplexAlgebraic> {
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let x = ring.generator(context)?;
    let x2 = ring.multiply(&x, &x, context)?;
    let one = ring.one(context)?;
    let poly = ring.add(&x2, &one, context)?;
    ComplexAlgebraic::from_root(&poly, 1, context)
}

/// Reconstructs a canonical [`RealAlgebraic`] from dense ascending-degree
/// minimal polynomial coefficients and 0-based real-root index.
fn real_algebraic_from_dense_id(
    coeffs: &[Rational],
    index: u64,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let poly = dense_id_polynomial(coeffs, context)?;
    RealAlgebraic::from_root(&poly, index, context)
}

/// Reconstructs a canonical [`ComplexAlgebraic`] from dense ascending-degree
/// minimal polynomial coefficients and 0-based `(Re, Im)` all-root index.
fn complex_algebraic_from_dense_id(
    coeffs: &[Rational],
    index: u64,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let poly = dense_id_polynomial(coeffs, context)?;
    ComplexAlgebraic::from_root(&poly, index, context)
}

/// Builds a univariate rational polynomial in `x` from dense ascending-degree
/// coefficients `[c_0, c_1, ..., c_d]`.
fn dense_id_polynomial(
    coeffs: &[Rational],
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let x = ring.generator(context)?;
    let mut poly = ring.zero(context)?;
    for coeff in coeffs.iter().rev() {
        context.charge(1)?;
        let prod = ring.multiply(&poly, &x, context)?;
        let c = ring.constant(coeff, context)?;
        poly = ring.add(&prod, &c, context)?;
    }
    Ok(poly)
}
