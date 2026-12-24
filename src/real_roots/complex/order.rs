//! Three-grade exact `(Re, Im)` ordering for complex algebraic numbers.
//!
//! Two complex roots are ordered by real part first, then imaginary part.
//! Whenever real-part intervals overlap, three grades decide equality of real
//! parts in turn without ever computing a $d^2$-degree projection or building
//! any polynomial of degree above $\max(d_1, d_2)$:
//!
//! 1. **Grade 1 (Conjugate pair):** same minimal polynomial and mirrored
//!    rectangles.
//! 2. **Grade 2 (Rational vertical line):** simplest rational $a$ in the
//!    real-part overlap tested via $\gcd(A, B)$ on $\mathrm{Re}(z) = a$.
//! 3. **Grade 3 ($\delta_{\mathrm{Re}}$ refinement):** local iterative
//!    refinement until real-part intervals separate or the sum of their widths
//!    falls below the exact separation bound $\delta_{\mathrm{Re}}$, failing
//!    with `ResourceLimit` rather than returning an approximate answer when
//!    limits are too tight.

use std::cmp::Ordering;

use crate::coefficient::Rationals;
use crate::context::StorageCost;
use crate::number::{Integer, Rational};
use crate::polynomial::Polynomial;
use crate::{Context, LimitScope, Result};

use super::super::algebraic::{RealAlgebraic, RealAlgebraicRepr, bisect_irreducible};
use super::super::comparison::same_polynomial_terms;
use super::super::sturm::{IntegerPoly, internal, to_primitive_integer_poly};
use super::ComplexRect;
use super::isolate::{
    LineKind, LineRestriction, VerticalRefiner, rects_open_overlap, refine_rect_horizontal,
    root_is_left_of_vertical_line,
};

/// Borrowed view of a canonical complex root used for `(Re, Im)` comparison.
pub(super) enum OrderTarget<'a> {
    Real(&'a RealAlgebraic),
    NonReal {
        minpoly: &'a Polynomial<Rationals>,
        rect: &'a ComplexRect,
    },
}

/// Compares two complex algebraic roots in exact `(Re, Im)` ascending order
/// without mutating either operand and without computing any $d^2$-degree
/// projection.
pub(super) fn compare_complex_order(
    left: OrderTarget<'_>,
    right: OrderTarget<'_>,
    context: &mut Context,
) -> Result<Ordering> {
    match (left, right) {
        (OrderTarget::Real(a), OrderTarget::Real(b)) => a.compare(b, context),
        (
            OrderTarget::Real(a),
            OrderTarget::NonReal {
                minpoly: mb,
                rect: rb,
            },
        ) => compare_real_to_nonreal(a, mb, rb, context),
        (
            OrderTarget::NonReal {
                minpoly: ma,
                rect: ra,
            },
            OrderTarget::Real(b),
        ) => compare_real_to_nonreal(b, ma, ra, context).map(Ordering::reverse),
        (
            OrderTarget::NonReal {
                minpoly: ma,
                rect: ra,
            },
            OrderTarget::NonReal {
                minpoly: mb,
                rect: rb,
            },
        ) => compare_nonreal_to_nonreal(ma, ra, mb, rb, context),
    }
}

/// Compares a real algebraic root `real` (with exact `Im = 0`) against a
/// non-real root `(minpoly, rect)` (with `im_lo > 0` or `im_hi < 0`).
fn compare_real_to_nonreal(
    real: &RealAlgebraic,
    minpoly: &Polynomial<Rationals>,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<Ordering> {
    let im_tie = if rect.im_hi.is_negative() {
        // Real root has Im = 0 > Im(nonreal) < 0.
        Ordering::Greater
    } else {
        // Real root has Im = 0 < Im(nonreal) > 0.
        Ordering::Less
    };

    match &real.repr {
        RealAlgebraicRepr::Rational(q) => {
            if q.compare(&rect.re_lo, context)? != Ordering::Greater {
                return Ok(Ordering::Less);
            }
            if q.compare(&rect.re_hi, context)? != Ordering::Less {
                return Ok(Ordering::Greater);
            }
            // Grade 2 on x = q directly.
            let prim = to_primitive_integer_poly(minpoly, context)?;
            let line = LineRestriction::build(&prim, LineKind::Vertical, q, context)?;
            if line.has_root_on_closed_segment(&rect.im_lo, &rect.im_hi, context)? {
                return Ok(im_tie);
            }
            if root_is_left_of_vertical_line(&prim, rect, q, &line, context)? {
                // Re(nonreal) < q => real > nonreal.
                Ok(Ordering::Greater)
            } else {
                // Re(nonreal) > q => real < nonreal.
                Ok(Ordering::Less)
            }
        }
        RealAlgebraicRepr::Irrational {
            minpoly: ma,
            interval: (la, ua),
            ..
        } => {
            if ua.compare(&rect.re_lo, context)? != Ordering::Greater {
                return Ok(Ordering::Less);
            }
            if rect.re_hi.compare(la, context)? != Ordering::Greater {
                return Ok(Ordering::Greater);
            }

            let prim_a = to_primitive_integer_poly(ma, context)?;
            let prim_b = to_primitive_integer_poly(minpoly, context)?;
            let k_re = delta_re_bit_threshold(&prim_a, &prim_b, true, context)?;

            let mut al = la.clone();
            let mut au = ua.clone();
            let mut a_left: Option<Ordering> = None;
            let mut br = rect.clone();
            let mut b_refiner = VerticalRefiner::new(&prim_b, &br, context)?;

            loop {
                context.charge(1)?;
                if au.compare(&br.re_lo, context)? != Ordering::Greater {
                    return Ok(Ordering::Less);
                }
                if br.re_hi.compare(&al, context)? != Ordering::Greater {
                    return Ok(Ordering::Greater);
                }

                // Check if width sum < 2^(-k_re) <= delta_Re while overlapping.
                let w_a = au.subtract(&al, context)?;
                let w_b = br.re_hi.subtract(&br.re_lo, context)?;
                let w_sum = w_a.add(&w_b, context)?;
                if rational_strictly_below_neg_pow2(&w_sum, k_re) {
                    return Ok(im_tie);
                }

                // Refine real interval and non-real box vertically on local copies
                // using pure dyadic bisections so denominator bit lengths grow by
                // at most 1 bit per iteration.
                a_left = Some(bisect_irreducible(ma, &mut al, &mut au, a_left, context)?);
                b_refiner.refine_once(&mut br, context)?;

                let temp = al
                    .storage()
                    .saturating_add(au.storage())
                    .saturating_add(br.storage());
                context.check_storage(temp, LimitScope::Temporary)?;
            }
        }
    }
}

/// Compares two non-real roots `(ma, ra)` and `(mb, rb)` by `(Re, Im)` using
/// the three-grade real-part equality procedure.
fn compare_nonreal_to_nonreal(
    ma: &Polynomial<Rationals>,
    ra: &ComplexRect,
    mb: &Polynomial<Rationals>,
    rb: &ComplexRect,
    context: &mut Context,
) -> Result<Ordering> {
    // Immediate real-part disjointness check.
    if ra.re_hi.compare(&rb.re_lo, context)? != Ordering::Greater {
        return Ok(Ordering::Less);
    }
    if rb.re_hi.compare(&ra.re_lo, context)? != Ordering::Greater {
        return Ok(Ordering::Greater);
    }

    let same_poly = same_polynomial_terms(ma, mb, context)?;

    // Identical root check when both come from the same minimal polynomial and
    // their isolating rectangles overlap (both contain the unique root in the
    // overlap, unless one is the conjugate mirror).
    if same_poly && rects_open_overlap(ra, rb, context)? {
        // Because each rectangle isolates a single root of ma, overlapping
        // rectangles on the same side of the real axis must hold the same root.
        let same_half = (ra.im_lo.is_positive() && rb.im_lo.is_positive())
            || (ra.im_hi.is_negative() && rb.im_hi.is_negative());
        if same_half {
            let prim = to_primitive_integer_poly(ma, context)?;
            let mut a_loc = ra.clone();
            let mut b_loc = rb.clone();
            // Verify whether they really are the same root: if `ra == rb` identical, fast path.
            if rects_equal(&a_loc, &b_loc) {
                return Ok(Ordering::Equal);
            }
            // Refine the intersection check: if both rectangles hold the same root,
            // check winding number on their intersection rectangle.
            let inter = ComplexRect {
                re_lo: max_rat(&a_loc.re_lo, &b_loc.re_lo, context)?,
                re_hi: min_rat(&a_loc.re_hi, &b_loc.re_hi, context)?,
                im_lo: max_rat(&a_loc.im_lo, &b_loc.im_lo, context)?,
                im_hi: min_rat(&a_loc.im_hi, &b_loc.im_hi, context)?,
            };
            if let super::isolate::WindingOutcome::Count(1) =
                super::isolate::rect_winding_number(&prim, &inter, context)?
            {
                return Ok(Ordering::Equal);
            }
            // Otherwise distinct roots whose outer caches happened to overlap: fall through
            // to general refinement below with copies.
            let _ = (&mut a_loc, &mut b_loc);
        }
    }

    // Grade 1: Conjugate pair (same minimal polynomial, mirrored rectangles).
    if same_poly && rects_are_conjugate_mirrors(ra, rb, context)? {
        return compare_im_parts_disjoint(ra, rb, context);
    }

    let prim_a = to_primitive_integer_poly(ma, context)?;
    let prim_b = to_primitive_integer_poly(mb, context)?;

    let mut a_loc = ra.clone();
    let mut b_loc = rb.clone();

    // Grade 2: Test the simplest rational vertical line in the real-part overlap.
    {
        let overlap_lo = max_rat(&a_loc.re_lo, &b_loc.re_lo, context)?;
        let overlap_hi = min_rat(&a_loc.re_hi, &b_loc.re_hi, context)?;
        if overlap_lo.compare(&overlap_hi, context)? == Ordering::Less {
            let a_rat = simplest_rational_in_open_interval(&overlap_lo, &overlap_hi, context)?;
            let line_a = LineRestriction::build(&prim_a, LineKind::Vertical, &a_rat, context)?;
            let line_b = if same_poly {
                None
            } else {
                Some(LineRestriction::build(
                    &prim_b,
                    LineKind::Vertical,
                    &a_rat,
                    context,
                )?)
            };
            let line_b_ref = line_b.as_ref().unwrap_or(&line_a);

            let on_a = line_a.has_root_on_closed_segment(&a_loc.im_lo, &a_loc.im_hi, context)?;
            let on_b =
                line_b_ref.has_root_on_closed_segment(&b_loc.im_lo, &b_loc.im_hi, context)?;
            match (on_a, on_b) {
                (true, true) => {
                    // Both roots lie on Re(z) = a_rat => equal real parts!
                    return compare_imaginary_parts_equal_re(
                        &prim_a, &mut a_loc, &prim_b, &mut b_loc, same_poly, context,
                    );
                }
                (true, false) => {
                    // Re(alpha) = a_rat, Re(beta) != a_rat.
                    return if root_is_left_of_vertical_line(
                        &prim_b, &b_loc, &a_rat, line_b_ref, context,
                    )? {
                        Ok(Ordering::Greater)
                    } else {
                        Ok(Ordering::Less)
                    };
                }
                (false, true) => {
                    // Re(alpha) != a_rat, Re(beta) = a_rat.
                    return if root_is_left_of_vertical_line(
                        &prim_a, &a_loc, &a_rat, &line_a, context,
                    )? {
                        Ok(Ordering::Less)
                    } else {
                        Ok(Ordering::Greater)
                    };
                }
                (false, false) => {
                    // Narrow both boxes against x = a_rat; they may separate immediately.
                    if root_is_left_of_vertical_line(&prim_a, &a_loc, &a_rat, &line_a, context)? {
                        a_loc.re_hi = a_rat.clone();
                    } else {
                        a_loc.re_lo = a_rat.clone();
                    }
                    if root_is_left_of_vertical_line(&prim_b, &b_loc, &a_rat, line_b_ref, context)?
                    {
                        b_loc.re_hi = a_rat;
                    } else {
                        b_loc.re_lo = a_rat;
                    }
                    if a_loc.re_hi.compare(&b_loc.re_lo, context)? != Ordering::Greater {
                        return Ok(Ordering::Less);
                    }
                    if b_loc.re_hi.compare(&a_loc.re_lo, context)? != Ordering::Greater {
                        return Ok(Ordering::Greater);
                    }
                }
            }
        }
    }

    // Grade 3: Iterative refinement bounded by delta_Re separation threshold.
    let k_re = delta_re_bit_threshold(&prim_a, &prim_b, false, context)?;
    let mut a_refiner = VerticalRefiner::new(&prim_a, &a_loc, context)?;
    let mut b_refiner = VerticalRefiner::new(&prim_b, &b_loc, context)?;
    loop {
        context.charge(1)?;
        if a_loc.re_hi.compare(&b_loc.re_lo, context)? != Ordering::Greater {
            return Ok(Ordering::Less);
        }
        if b_loc.re_hi.compare(&a_loc.re_lo, context)? != Ordering::Greater {
            return Ok(Ordering::Greater);
        }

        let w_a = a_loc.re_hi.subtract(&a_loc.re_lo, context)?;
        let w_b = b_loc.re_hi.subtract(&b_loc.re_lo, context)?;
        let w_sum = w_a.add(&w_b, context)?;
        if rational_strictly_below_neg_pow2(&w_sum, k_re) {
            return compare_imaginary_parts_equal_re(
                &prim_a, &mut a_loc, &prim_b, &mut b_loc, same_poly, context,
            );
        }

        a_refiner.refine_once(&mut a_loc, context)?;
        b_refiner.refine_once(&mut b_loc, context)?;

        let temp = a_loc.storage().saturating_add(b_loc.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    }
}

/// Compares the imaginary parts of two non-real roots whose real parts are
/// already proved equal, refining horizontally on local copies if their
/// imaginary intervals overlap.
fn compare_imaginary_parts_equal_re(
    prim_a: &IntegerPoly,
    a_loc: &mut ComplexRect,
    prim_b: &IntegerPoly,
    b_loc: &mut ComplexRect,
    same_poly: bool,
    context: &mut Context,
) -> Result<Ordering> {
    loop {
        context.charge(1)?;
        if a_loc.im_hi.compare(&b_loc.im_lo, context)? != Ordering::Greater {
            return Ok(Ordering::Less);
        }
        if b_loc.im_hi.compare(&a_loc.im_lo, context)? != Ordering::Greater {
            return Ok(Ordering::Greater);
        }
        // If both have the same minimal polynomial and overlap on the same
        // half-plane with equal real parts, they can only overlap infinitely if
        // they are the exact same root.
        if same_poly && rects_open_overlap(a_loc, b_loc, context)? {
            let inter = ComplexRect {
                re_lo: max_rat(&a_loc.re_lo, &b_loc.re_lo, context)?,
                re_hi: min_rat(&a_loc.re_hi, &b_loc.re_hi, context)?,
                im_lo: max_rat(&a_loc.im_lo, &b_loc.im_lo, context)?,
                im_hi: min_rat(&a_loc.im_hi, &b_loc.im_hi, context)?,
            };
            if let super::isolate::WindingOutcome::Count(1) =
                super::isolate::rect_winding_number(prim_a, &inter, context)?
            {
                return Ok(Ordering::Equal);
            }
        }
        refine_rect_horizontal(prim_a, a_loc, context)?;
        refine_rect_horizontal(prim_b, b_loc, context)?;
        let temp = a_loc.storage().saturating_add(b_loc.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    }
}

fn compare_im_parts_disjoint(
    ra: &ComplexRect,
    rb: &ComplexRect,
    context: &mut Context,
) -> Result<Ordering> {
    if ra.im_hi.compare(&rb.im_lo, context)? != Ordering::Greater {
        Ok(Ordering::Less)
    } else if rb.im_hi.compare(&ra.im_lo, context)? != Ordering::Greater {
        Ok(Ordering::Greater)
    } else {
        Err(internal(
            "conjugate mirrored rectangles overlapped in imaginary part",
        ))
    }
}

fn rects_are_conjugate_mirrors(
    ra: &ComplexRect,
    rb: &ComplexRect,
    context: &mut Context,
) -> Result<bool> {
    if ra.re_lo != rb.re_lo || ra.re_hi != rb.re_hi {
        return Ok(false);
    }
    let neg_b_hi = rb.im_hi.negate(context)?;
    let neg_b_lo = rb.im_lo.negate(context)?;
    Ok(ra.im_lo == neg_b_hi && ra.im_hi == neg_b_lo)
}

fn rects_equal(ra: &ComplexRect, rb: &ComplexRect) -> bool {
    ra.re_lo == rb.re_lo && ra.re_hi == rb.re_hi && ra.im_lo == rb.im_lo && ra.im_hi == rb.im_hi
}

/// Computes an exact `u64` bit threshold $K_{\mathrm{Re}}$ such that
/// $2^{-K_{\mathrm{Re}}} < \delta_{\mathrm{Re}}$, where
/// $\delta_{\mathrm{Re}} = \frac{1}{2 \ell_1 \ell_2} \bigl(2 \ell_1 \ell_2 (B_1 + B_2)\bigr)^{-(d_1^2 d_2^2 - 1)}$.
///
/// Uses only exact integer arithmetic (no floating-point operations) and does
/// not construct the huge integer $\delta_{\mathrm{Re}}^{-1}$ itself.
pub(super) fn delta_re_bit_threshold(
    prim_a: &IntegerPoly,
    prim_b: &IntegerPoly,
    first_is_real: bool,
    context: &mut Context,
) -> Result<u64> {
    let d1 = prim_a.degree()?;
    let d2 = prim_b.degree()?;
    let l1 = prim_a.leading_coeff()?.absolute(context)?;
    let l2 = prim_b.leading_coeff()?.absolute(context)?;
    let b1 = tight_integer_cauchy_bound(prim_a, context)?;
    let b2 = tight_integer_cauchy_bound(prim_b, context)?;

    // M = 2 * l1 * l2, S = M * (B1 + B2).
    // When first_is_real, 2*l1*l2*(alpha - Re(beta)) has degree at most d1 * d2 * (d2 - 1) <= d1 * d2^2;
    // otherwise both are non-real and the degree is bounded by d1^2 * d2^2.
    let two = Integer::from(2_i64);
    let m = two.multiply(&l1, context)?.multiply(&l2, context)?;
    let b_sum = b1.add(&b2, context)?;
    let s = m.multiply(&b_sum, context)?;

    let deg_prod = if first_is_real {
        d1.checked_mul(d2).and_then(|v| v.checked_mul(d2))
    } else {
        d1.checked_mul(d1)
            .and_then(|v| v.checked_mul(d2))
            .and_then(|v| v.checked_mul(d2))
    };
    let e = deg_prod
        .and_then(|v| v.checked_sub(1))
        .ok_or_else(|| internal("equal-real-part separation exponent overflow"))?;

    let exp_bits = e
        .checked_mul(eighth_power_bits(&s, context)?)
        .map(|p| p.div_ceil(8))
        .ok_or_else(|| internal("equal-real-part separation bit threshold overflow"))?;

    m.bits()
        .checked_add(exp_bits)
        .ok_or_else(|| internal("equal-real-part separation bit threshold overflow"))
}

/// The bits of the longest base for which [`eighth_power_bits`] charges its
/// squarings. Release 0.2 built $S^8$ when it had at most `max_integer_bits`
/// bits, 4,096 by default, and charged nothing for a longer base. A charge for
/// it would take away results that release 0.2 gives under the default limits.
const CHARGED_BASE_BITS: u64 = 512;

/// An upper bound on the bits of $S^8$ for a positive `s`, which gives
/// $\log_2 S$ to an eighth of a bit without building the power, so it depends on
/// `s` alone and on no limit. It comes from the 16 leading bits of `s`, rounded
/// up: exact for $S < 2^{16}$, otherwise at most one bit above, and never above 8
/// times the bits of `s`.
///
/// Splitting `s` is linear in its bits, which the products that gave it were
/// charged for. The three squarings are charged up to [`CHARGED_BASE_BITS`].
pub(super) fn eighth_power_bits(s: &Integer, context: &mut Context) -> Result<u64> {
    let overflow = || internal("equal-real-part separation bit threshold overflow");
    let shift = s.bits().saturating_sub(16);
    let unit = Integer::from(1_i64).shl_bits(usize::try_from(shift).map_err(|_| overflow())?);
    let (head, rest) = s.div_rem_rounded(&unit)?;
    let inexact = u128::from(!rest.is_zero());
    let mut power = u128::from(head.magnitude_u64().ok_or_else(overflow)?) + inexact;
    let charged = s.bits() <= CHARGED_BASE_BITS;
    for _ in 0..3 {
        if charged {
            context.charge(1)?;
        }
        // At most $2^{128}$, and that only when `s` is not exact.
        power = power.saturating_mul(power);
    }
    // $S^8$ is below the power of a head that was rounded up.
    let head_bits = u64::from(u128::BITS - (power - inexact).leading_zeros());
    shift
        .checked_mul(8)
        .and_then(|low| low.checked_add(head_bits))
        .ok_or_else(overflow)
}

/// Computes a tight strict integer upper bound $B = 1 + \lceil \max_{i < d} |a_i| / |a_d| \rceil$
/// on the moduli of all complex roots of `poly`.
fn tight_integer_cauchy_bound(poly: &IntegerPoly, context: &mut Context) -> Result<Integer> {
    let lc_abs = poly.leading_coeff()?.absolute(context)?;
    let mut max_other = Integer::from(0_i64);
    let last_idx = poly.terms.len() - 1;
    let mut i = 0_usize;
    while i < last_idx {
        context.charge(1)?;
        let abs_c = poly.terms[i].1.absolute(context)?;
        if abs_c > max_other {
            max_other = abs_c;
        }
        i += 1;
    }
    let div = max_other.divide_with_remainder(&lc_abs, context)?;
    let mut bound = div.quotient().add(&Integer::from(1_i64), context)?;
    if !div.remainder().is_zero() {
        bound = bound.add(&Integer::from(1_i64), context)?;
    }
    // Add 1 to ensure a strict bound even when max_other is an exact multiple of lc_abs.
    bound.add(&Integer::from(1_i64), context)
}

/// Returns `true` when positive rational `w = p/q` is guaranteed strictly below
/// $2^{-k}$: since $p < 2^{\mathrm{bits}(p)}$ and $q \ge 2^{\mathrm{bits}(q) - 1}$,
/// $p/q < 2^{\mathrm{bits}(p) - \mathrm{bits}(q) + 1} \le 2^{-k}$ whenever
/// $\mathrm{bits}(q) \ge \mathrm{bits}(p) + k + 1$.
fn rational_strictly_below_neg_pow2(w: &Rational, k: u64) -> bool {
    if !w.is_positive() {
        return true;
    }
    let p_bits = w.numerator().bits();
    let q_bits = w.denominator().bits();
    q_bits >= p_bits.saturating_add(k).saturating_add(1)
}

/// Finds the unique simplest rational (minimum positive denominator, and among
/// ties minimum absolute numerator) strictly inside the open interval `(lo, hi)`
/// using the iterative continued-fraction algorithm.
pub(super) fn simplest_rational_in_open_interval(
    lo: &Rational,
    hi: &Rational,
    context: &mut Context,
) -> Result<Rational> {
    if lo.compare(hi, context)? != Ordering::Less {
        return Err(internal(
            "simplest_rational_in_open_interval requires lo < hi",
        ));
    }
    if lo.is_negative() && hi.is_positive() {
        context.charge(1)?;
        return Ok(Rational::from(0_i64));
    }
    let negate_result = hi.is_negative() || hi.is_zero();
    let (mut a, mut b, mut c, mut d) = if negate_result {
        let new_lo = hi.negate(context)?;
        let new_hi = lo.negate(context)?;
        (
            new_lo.numerator().clone(),
            new_lo.denominator().clone(),
            new_hi.numerator().clone(),
            new_hi.denominator().clone(),
        )
    } else {
        (
            lo.numerator().clone(),
            lo.denominator().clone(),
            hi.numerator().clone(),
            hi.denominator().clone(),
        )
    };

    // Maintain Mobius matrix [[p0, p1], [q0, q1]] mapping t -> (p0*t + p1)/(q0*t + q1).
    let mut p0 = Integer::from(1_i64);
    let mut p1 = Integer::from(0_i64);
    let mut q0 = Integer::from(0_i64);
    let mut q1 = Integer::from(1_i64);

    let result_pos = loop {
        context.charge(1)?;
        let div_a = a.divide_with_remainder(&b, context)?;
        let qa = div_a.quotient().clone();
        let ra = div_a.remainder().clone();

        let div_c = c.divide_with_remainder(&d, context)?;
        let qc = div_c.quotient().clone();
        let rc = div_c.remainder().clone();

        let qa_plus_1 = qa.add(&Integer::from(1_i64), context)?;
        let strict_int_inside = qa_plus_1 < qc || (qa_plus_1 == qc && !rc.is_zero());

        if strict_int_inside {
            // Integer k = qa + 1 lies strictly inside (a/b, c/d).
            let num = p0.multiply(&qa_plus_1, context)?.add(&p1, context)?;
            let den = q0.multiply(&qa_plus_1, context)?.add(&q1, context)?;
            break Rational::new(num, den, context)?;
        }

        if qa_plus_1 == qc && rc.is_zero() {
            if ra.is_zero() {
                // Interval is (qa, qa + 1): pick qa + 1/2 = (2*qa + 1) / 2.
                let two = Integer::from(2_i64);
                let two_qa_1 = qa
                    .multiply(&two, context)?
                    .add(&Integer::from(1_i64), context)?;
                let num = p0
                    .multiply(&two_qa_1, context)?
                    .add(&p1.multiply(&two, context)?, context)?;
                let den = q0
                    .multiply(&two_qa_1, context)?
                    .add(&q1.multiply(&two, context)?, context)?;
                break Rational::new(num, den, context)?;
            }
            // Interval is (qa + ra/b, qa + 1): update matrix with qa, invert to (1/1, b/ra).
            let next_p0 = p0.multiply(&qa, context)?.add(&p1, context)?;
            let next_q0 = q0.multiply(&qa, context)?.add(&q1, context)?;
            p1 = p0;
            q1 = q0;
            p0 = next_p0;
            q0 = next_q0;
            a = Integer::from(1_i64);
            let old_b = b;
            b = Integer::from(1_i64);
            c = old_b;
            d = ra;
            continue;
        }

        // Now qa == qc.
        if ra.is_zero() {
            // Interval is (qa, qa + rc/d) with 0 < rc < d: pick qa + 1/(floor(d/rc) + 1).
            let k_div = d.divide_with_remainder(&rc, context)?;
            let k = k_div.quotient().add(&Integer::from(1_i64), context)?;
            // t = (qa * k + 1) / k.
            let tk_num = qa
                .multiply(&k, context)?
                .add(&Integer::from(1_i64), context)?;
            let num = p0
                .multiply(&tk_num, context)?
                .add(&p1.multiply(&k, context)?, context)?;
            let den = q0
                .multiply(&tk_num, context)?
                .add(&q1.multiply(&k, context)?, context)?;
            break Rational::new(num, den, context)?;
        }

        // Both fractional parts lie strictly in (0, 1): update matrix with qa and invert.
        let next_p0 = p0.multiply(&qa, context)?.add(&p1, context)?;
        let next_q0 = q0.multiply(&qa, context)?.add(&q1, context)?;
        p1 = p0;
        q1 = q0;
        p0 = next_p0;
        q0 = next_q0;
        let old_b = b;
        let old_d = d;
        a = old_d;
        b = rc;
        c = old_b;
        d = ra;

        let temp = p0
            .storage()
            .saturating_add(p1.storage())
            .saturating_add(q0.storage())
            .saturating_add(q1.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    };

    if negate_result {
        result_pos.negate(context)
    } else {
        Ok(result_pos)
    }
}

fn min_rat(a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
    if a.compare(b, context)? == Ordering::Less {
        Ok(a.clone())
    } else {
        Ok(b.clone())
    }
}

fn max_rat(a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
    if a.compare(b, context)? == Ordering::Greater {
        Ok(a.clone())
    } else {
        Ok(b.clone())
    }
}
