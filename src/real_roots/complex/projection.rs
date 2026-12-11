//! Dedicated real-part, imaginary-part, and squared-modulus projections for
//! [`ComplexAlgebraic`].
//!
//! These three operations are the ONLY code paths in the crate permitted to
//! build $d^2$-degree projection polynomials (`Res_y(m(y), m(2x - y))`,
//! `Res_y(m(y), m(y - t))` with $t^2 = -4 x^2$, and `Res_y(m(y), y^d m(x/y))`).
//! Under `#[cfg(test)]`, a thread-local counter verifies that representation,
//! isolation, equality, and ordering never call into this module.

use std::cmp::Ordering;

use crate::algebra::subresultant_resultant;
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, LimitField, LimitScope, Result};

use super::super::DEGREE_WIDTH;
use super::super::algebraic::arithmetic::{
    horner_compose, newton_interpolate, product_slice_poly, sample_point, squarefree_part,
};
use super::super::algebraic::eval::interval_power;
use super::super::algebraic::{RealAlgebraic, canonicalize_from_poly_and_interval};
use super::super::sturm::{Sturm, internal, to_primitive_integer_poly};
use super::isolate::{refine_rect_both, refine_rect_horizontal, refine_rect_vertical};
use super::{ComplexAlgebraic, ComplexAlgebraicRepr, ComplexRect};

#[cfg(test)]
std::thread_local! {
    static PROJECTION_CALL_COUNT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Resets the test-only $d^2$-projection call counter on the current thread.
#[cfg(test)]
pub(crate) fn reset_projection_call_count() {
    PROJECTION_CALL_COUNT.with(|c| c.set(0));
}

/// Reads the test-only $d^2$-projection call counter on the current thread.
#[cfg(test)]
pub(crate) fn projection_call_count() -> u64 {
    PROJECTION_CALL_COUNT.with(std::cell::Cell::get)
}

#[cfg(test)]
fn record_projection_call() {
    PROJECTION_CALL_COUNT.with(|c| c.set(c.get().saturating_add(1)));
}

#[cfg(not(test))]
const fn record_projection_call() {}

impl ComplexAlgebraic {
    /// Exact real part $\mathrm{Re}(z)$ as a canonical [`RealAlgebraic`].
    ///
    /// Uses direct fast paths for real values and degree-$2$ non-real values,
    /// and the dedicated projection resultant $\mathrm{Res}_y(m(y), m(2x - y))$
    /// for degree $\ge 3$ non-real values.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn real_part(&self, context: &mut Context) -> Result<RealAlgebraic> {
        let mark = context.mark();
        let result = self.real_part_inner(context);
        context.restore(mark);
        result
    }

    fn real_part_inner(&self, context: &mut Context) -> Result<RealAlgebraic> {
        self.check(context)?;
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => {
                context.charge(1)?;
                Ok(r.clone())
            }
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
                if minpoly.degree() == Some(2) {
                    let b = coeff_at_degree(minpoly, 1);
                    let neg_b = b.negate(context)?;
                    let re = neg_b.divide(&Rational::from(2_i64), context)?;
                    return RealAlgebraic::from_rational(&re, context);
                }
                record_projection_call();
                project_real_part_higher(minpoly, rect, context)
            }
        }
    }

    /// Exact imaginary part $\mathrm{Im}(z)$ as a canonical [`RealAlgebraic`].
    ///
    /// Uses direct fast paths for real values (`0`) and degree-$2$ non-real
    /// values, and the dedicated rational-coefficient projection derived from
    /// $\mathrm{Res}_y(m(y), m(y - t)) / (-t)^d$ with $t^2 = -4 x^2$ for
    /// degree $\ge 3$ non-real values.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn imag_part(&self, context: &mut Context) -> Result<RealAlgebraic> {
        let mark = context.mark();
        let result = self.imag_part_inner(context);
        context.restore(mark);
        result
    }

    fn imag_part_inner(&self, context: &mut Context) -> Result<RealAlgebraic> {
        self.check(context)?;
        match &self.repr {
            ComplexAlgebraicRepr::Real(_) => {
                RealAlgebraic::from_rational(&Rational::from(0_i64), context)
            }
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
                if minpoly.degree() == Some(2) {
                    // For x^2 + b*x + c with b^2 - 4c < 0, Im^2 = c - b^2/4 > 0.
                    let b = coeff_at_degree(minpoly, 1);
                    let c = coeff_at_degree(minpoly, 0);
                    let b2 = b.multiply(&b, context)?;
                    let b2_over_4 = b2.divide(&Rational::from(4_i64), context)?;
                    let im_sq = c.subtract(&b2_over_4, context)?;
                    let mag =
                        RealAlgebraic::from_rational(&im_sq, context)?.nth_root(2, context)?;
                    return if rect.im_hi.is_negative() {
                        mag.negate(context)
                    } else {
                        Ok(mag)
                    };
                }
                record_projection_call();
                project_imag_part_higher(minpoly, rect, context)
            }
        }
    }

    /// Exact squared modulus $|z|^2 = z \bar z = \mathrm{Re}(z)^2 + \mathrm{Im}(z)^2$
    /// as a canonical nonnegative [`RealAlgebraic`].
    ///
    /// Uses direct fast paths for real values ($r^2$) and degree-$2$ non-real
    /// values (constant term $c$ of monic $x^2 + bx + c$), and the dedicated
    /// product projection $\mathrm{Res}_y(m(y), y^d m(x/y))$ for degree $\ge 3$
    /// non-real values.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn norm2(&self, context: &mut Context) -> Result<RealAlgebraic> {
        let mark = context.mark();
        let result = self.norm2_inner(context);
        context.restore(mark);
        result
    }

    fn norm2_inner(&self, context: &mut Context) -> Result<RealAlgebraic> {
        self.check(context)?;
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => r.multiply(r, context),
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
                if minpoly.degree() == Some(2) {
                    let c = coeff_at_degree(minpoly, 0);
                    return RealAlgebraic::from_rational(&c, context);
                }
                record_projection_call();
                project_norm2_higher(minpoly, rect, context)
            }
        }
    }
}

/// Computes $\mathrm{Re}(\alpha)$ for a non-real root $\alpha$ of monic
/// irreducible $m$ ($\deg m \ge 3$) via $R_{\mathrm{Re}}(x) = \mathrm{Res}_y(m(y), m(2x - y))$.
fn project_real_part_higher(
    minpoly: &Polynomial<Rationals>,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let Some(d) = minpoly.degree() else {
        return Err(internal("non-real algebraic number has zero minpoly"));
    };
    let prod_deg = d.checked_mul(d);
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, prod_deg, None)?;
    let n = usize::try_from(prod_deg.ok_or_else(|| internal("projection degree overflow"))?)
        .map_err(|_| internal("projection degree exceeds usize"))?;

    let ring_y = PolynomialRing::new(Rationals, "y", context)?;
    let y = ring_y.generator(context)?;
    let two = Rational::from(2_i64);

    let sample_count = u64::try_from(n + 1).map_err(|_| internal("sample count exceeds u64"))?;
    context.check_storage(Storage::new(sample_count, 0), LimitScope::Temporary)?;
    let mut xs = Vec::with_capacity(n + 1);
    let mut ys = Vec::with_capacity(n + 1);
    let mut sample_storage = Storage::ZERO;
    let mut k = 0_usize;
    while k <= n {
        context.charge(1)?;
        let x0 = sample_point(k);
        let two_x0 = x0.multiply(&two, context)?;
        let two_x0_poly = ring_y.constant(&two_x0, context)?;
        let arg = ring_y.subtract(&two_x0_poly, &y, context)?;
        let m_shifted = horner_compose(&ring_y, minpoly, &arg, context)?;
        let val = subresultant_resultant(&ring_y, minpoly, &m_shifted, context)?;
        sample_storage = sample_storage
            .saturating_add(x0.storage())
            .saturating_add(val.storage());
        context.check_storage(sample_storage, LimitScope::Temporary)?;
        xs.push(x0);
        ys.push(val);
        k += 1;
    }

    let ring_x = PolynomialRing::new(Rationals, "x", context)?;
    let proj = newton_interpolate(&ring_x, &xs, &ys, context)?;
    let sqf = squarefree_part(&ring_x, &proj, context)?;
    let sturm = Sturm::new(&sqf, context)?;
    let prim = to_primitive_integer_poly(minpoly, context)?;

    let mut loc = rect.clone();
    loop {
        context.charge(1)?;
        let low_zero = sturm.evaluate_base_sign(&loc.re_lo, context)? == Ordering::Equal;
        let high_zero = sturm.evaluate_base_sign(&loc.re_hi, context)? == Ordering::Equal;
        if !low_zero && !high_zero {
            let count = sturm.closed_count(Some(&loc.re_lo), Some(&loc.re_hi), context)?;
            if count == 0 {
                return Err(internal(
                    "real-part projection interval contains no real root",
                ));
            }
            if count == 1 {
                break;
            }
        }
        refine_rect_vertical(&prim, &mut loc, context)?;
        context.check_storage(loc.storage(), LimitScope::Temporary)?;
    }

    canonicalize_from_poly_and_interval(&ring_x, &sqf, &loc.re_lo, &loc.re_hi, context)
}

/// Computes $\mathrm{Im}(\alpha)$ for a non-real root $\alpha$ of monic
/// irreducible $m$ ($\deg m \ge 3$) using only rational coefficients:
///
/// Let $S(t) = \mathrm{Res}_y(m(y), m(y - t)) = (-t)^d G(t^2)$ where $G(s)$
/// has degree $d(d-1)/2$. Then $u = \mathrm{Im}(\alpha)$ satisfies
/// $2 i u = \alpha - \bar\alpha$, so $G(-4 u^2) = 0$.
fn project_imag_part_higher(
    minpoly: &Polynomial<Rationals>,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let Some(d) = minpoly.degree() else {
        return Err(internal("non-real algebraic number has zero minpoly"));
    };
    let pair_deg = d.checked_mul(d - 1);
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, pair_deg, None)?;
    let half_deg = pair_deg
        .map(|v| v / 2)
        .ok_or_else(|| internal("imaginary projection degree overflow"))?;
    let n = usize::try_from(half_deg).map_err(|_| internal("projection degree exceeds usize"))?;
    let d_i64 = i64::try_from(d).map_err(|_| internal("polynomial degree exceeds i64::MAX"))?;

    let ring_y = PolynomialRing::new(Rationals, "y", context)?;
    let y = ring_y.generator(context)?;

    // Sample t_k = 1, 2, ..., n + 1 so s_k = t_k^2 are distinct positive integers
    // and (-t_k)^d is nonzero.
    let sample_count = u64::try_from(n + 1).map_err(|_| internal("sample count exceeds u64"))?;
    context.check_storage(Storage::new(sample_count, 0), LimitScope::Temporary)?;
    let mut ss = Vec::with_capacity(n + 1);
    let mut gs = Vec::with_capacity(n + 1);
    let mut sample_storage = Storage::ZERO;
    let mut k = 0_usize;
    while k <= n {
        context.charge(1)?;
        let t0 = Rational::from((k + 1) as i64);
        let t0_poly = ring_y.constant(&t0, context)?;
        let arg = ring_y.subtract(&y, &t0_poly, context)?;
        let m_shifted = horner_compose(&ring_y, minpoly, &arg, context)?;
        let res = subresultant_resultant(&ring_y, minpoly, &m_shifted, context)?;
        let neg_t0 = t0.negate(context)?;
        let denom = neg_t0.power(d_i64, context)?;
        let g_val = res.divide(&denom, context)?;
        let s0 = t0.multiply(&t0, context)?;
        sample_storage = sample_storage
            .saturating_add(s0.storage())
            .saturating_add(g_val.storage());
        context.check_storage(sample_storage, LimitScope::Temporary)?;
        ss.push(s0);
        gs.push(g_val);
        k += 1;
    }

    let ring_x = PolynomialRing::new(Rationals, "x", context)?;
    let g_poly = newton_interpolate(&ring_x, &ss, &gs, context)?;

    // Build P_Im(x) = G(-4 * x^2).
    let x = ring_x.generator(context)?;
    let x2 = ring_x.multiply(&x, &x, context)?;
    let neg_four = ring_x.constant(&Rational::from(-4_i64), context)?;
    let neg_four_x2 = ring_x.multiply(&neg_four, &x2, context)?;
    let proj = horner_compose(&ring_x, &g_poly, &neg_four_x2, context)?;

    let sqf = squarefree_part(&ring_x, &proj, context)?;
    let sturm = Sturm::new(&sqf, context)?;
    let prim = to_primitive_integer_poly(minpoly, context)?;

    let mut loc = rect.clone();
    loop {
        context.charge(1)?;
        let low_zero = sturm.evaluate_base_sign(&loc.im_lo, context)? == Ordering::Equal;
        let high_zero = sturm.evaluate_base_sign(&loc.im_hi, context)? == Ordering::Equal;
        if !low_zero && !high_zero {
            let count = sturm.closed_count(Some(&loc.im_lo), Some(&loc.im_hi), context)?;
            if count == 0 {
                return Err(internal(
                    "imag-part projection interval contains no real root",
                ));
            }
            if count == 1 {
                break;
            }
        }
        refine_rect_horizontal(&prim, &mut loc, context)?;
        context.check_storage(loc.storage(), LimitScope::Temporary)?;
    }

    canonicalize_from_poly_and_interval(&ring_x, &sqf, &loc.im_lo, &loc.im_hi, context)
}

/// Computes $|\alpha|^2 = \alpha \bar\alpha$ for a non-real root $\alpha$ of
/// monic irreducible $m$ ($\deg m \ge 3$) via $R_{\mathrm{norm2}}(x) = \mathrm{Res}_y(m(y), y^d m(x/y))$.
fn project_norm2_higher(
    minpoly: &Polynomial<Rationals>,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let Some(d) = minpoly.degree() else {
        return Err(internal("non-real algebraic number has zero minpoly"));
    };
    let prod_deg = d.checked_mul(d);
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, prod_deg, None)?;
    let n = usize::try_from(prod_deg.ok_or_else(|| internal("projection degree overflow"))?)
        .map_err(|_| internal("projection degree exceeds usize"))?;

    let ring_y = PolynomialRing::new(Rationals, "y", context)?;

    let sample_count = u64::try_from(n + 1).map_err(|_| internal("sample count exceeds u64"))?;
    context.check_storage(Storage::new(sample_count, 0), LimitScope::Temporary)?;
    let mut xs = Vec::with_capacity(n + 1);
    let mut ys = Vec::with_capacity(n + 1);
    let mut sample_storage = Storage::ZERO;
    let mut k = 0_usize;
    while k <= n {
        context.charge(1)?;
        let x0 = sample_point(k);
        let m_scaled = product_slice_poly(&ring_y, minpoly, d, &x0, context)?;
        let val = subresultant_resultant(&ring_y, minpoly, &m_scaled, context)?;
        sample_storage = sample_storage
            .saturating_add(x0.storage())
            .saturating_add(val.storage());
        context.check_storage(sample_storage, LimitScope::Temporary)?;
        xs.push(x0);
        ys.push(val);
        k += 1;
    }

    let ring_x = PolynomialRing::new(Rationals, "x", context)?;
    let proj = newton_interpolate(&ring_x, &xs, &ys, context)?;
    let sqf = squarefree_part(&ring_x, &proj, context)?;
    let sturm = Sturm::new(&sqf, context)?;
    let prim = to_primitive_integer_poly(minpoly, context)?;

    let mut loc = rect.clone();
    let (n_lo, n_hi) = loop {
        context.charge(1)?;
        let (re2_lo, re2_hi) = interval_power(&loc.re_lo, &loc.re_hi, 2, context)?;
        let (im2_lo, im2_hi) = interval_power(&loc.im_lo, &loc.im_hi, 2, context)?;
        let lo = re2_lo.add(&im2_lo, context)?;
        let hi = re2_hi.add(&im2_hi, context)?;
        let low_zero = sturm.evaluate_base_sign(&lo, context)? == Ordering::Equal;
        let high_zero = sturm.evaluate_base_sign(&hi, context)? == Ordering::Equal;
        if !low_zero && !high_zero {
            let count = sturm.closed_count(Some(&lo), Some(&hi), context)?;
            if count == 0 {
                return Err(internal("norm2 projection interval contains no real root"));
            }
            if count == 1 {
                break (lo, hi);
            }
        }
        refine_rect_both(&prim, &mut loc, context)?;
        context.check_storage(loc.storage(), LimitScope::Temporary)?;
    };

    canonicalize_from_poly_and_interval(&ring_x, &sqf, &n_lo, &n_hi, context)
}

/// Reads the coefficient of $x^k$ in `poly` (or `0` if absent).
fn coeff_at_degree(poly: &Polynomial<Rationals>, target: u64) -> Rational {
    for (&deg, coeff) in poly.degrees().iter().zip(poly.coefficients().iter()) {
        if deg == target {
            return coeff.clone();
        }
    }
    Rational::from(0_i64)
}
